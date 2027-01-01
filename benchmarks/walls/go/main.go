// The same work as walls.c in Go.
//
//	walls classic : one goroutine per source, which waits for its values
//	walls delta   : one goroutine receives everything and adds
package main

import (
	"fmt"
	"os"
	"runtime"
	"slices"
	"strconv"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
)

type msg struct {
	src, val uint32
	t        int64
}

func env(name string, fallback int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil {
		return v
	}
	return fallback
}

func main() {
	sources, each, interval := env("W_SOURCES", 10000), env("W_EACH", 400), int64(env("W_INTERVAL", 0))
	total := sources * each
	order := make([]uint32, total)
	for i := range order {
		order[i] = uint32(i)
	}
	rng := uint64(0x9E3779B97F4A7C15)
	for i := total - 1; i > 0; i-- {
		rng ^= rng << 13
		rng ^= rng >> 7
		rng ^= rng << 17
		j := rng % uint64(i+1)
		order[i], order[j] = order[j], order[i]
	}
	base := time.Now()
	now := func() int64 { return int64(time.Since(base)) + 1 }
	lat := make([]uint32, total/64+2)
	var nlat atomic.Int64
	seen := func(m msg) {
		if m.t != 0 {
			lat[nlat.Add(1)-1] = uint32(now() - m.t)
		}
	}
	var totals [64]atomic.Int64
	var wg sync.WaitGroup // the wall
	var send func(msg)

	if os.Args[1] == "classic" {
		ch := make([]chan msg, sources)
		var ready sync.WaitGroup
		ready.Add(sources)
		wg.Add(sources)
		for s := range ch {
			ch[s] = make(chan msg, 4)
			go func(s int) {
				ready.Done()
				sum := int64(0)
				for range each {
					m := <-ch[s]
					sum += int64(m.val)
					seen(m)
				}
				totals[s&63].Add(sum)
				wg.Done()
			}(s)
		}
		ready.Wait()
		send = func(m msg) { ch[m.src] <- m }
	} else {
		ch := make(chan msg, 65536)
		wg.Add(1)
		go func() {
			var local [64]int64
			for range total {
				m := <-ch
				local[m.src&63] += int64(m.val)
				seen(m)
			}
			for g := range local {
				totals[g].Store(local[g])
			}
			wg.Done()
		}()
		send = func(m msg) { ch <- m }
	}

	runtime.LockOSThread()
	start := now()
	next := start
	for m := range total {
		if interval != 0 {
			next += interval
			for now() < next {
				runtime.Gosched() // lets a woken goroutine run at once
			}
		}
		id := int(order[m])
		src, k := uint32(id/each), uint32(id%each)
		t := int64(0)
		if m%64 == 0 {
			t = now()
		}
		send(msg{src, (src*2654435761 + k*40503) % 1000, t})
	}
	wg.Wait()
	wall := now() - start

	checksum := int64(0)
	for g := range totals {
		checksum += int64(g+1) * totals[g].Load()
	}
	l := lat[:nlat.Load()]
	slices.Sort(l)
	var u syscall.Rusage
	syscall.Getrusage(syscall.RUSAGE_SELF, &u)
	fmt.Printf("%d %.2f %d %d %d\n", checksum, float64(wall)/1e6, l[len(l)/2], l[len(l)*99/100], u.Maxrss)
}
