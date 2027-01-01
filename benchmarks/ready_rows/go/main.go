// The same work as ready.c, one goroutine per task: ready VARIANT TASKS INTERVAL_NS EVENTS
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
	"unsafe"
)

type task struct {
	count, acc uint64
	_          [6]uint64
}

func threadCPU() int64 {
	var ts syscall.Timespec
	syscall.Syscall(syscall.SYS_CLOCK_GETTIME, 3, uintptr(unsafe.Pointer(&ts)), 0)
	return ts.Nano()
}

func processCPU() int64 {
	var u syscall.Rusage
	syscall.Getrusage(syscall.RUSAGE_SELF, &u)
	return u.Utime.Nano() + u.Stime.Nano()
}

func main() {
	n, _ := strconv.Atoi(os.Args[2])
	interval, _ := strconv.ParseInt(os.Args[3], 10, 64)
	events, _ := strconv.ParseInt(os.Args[4], 10, 64)

	busy := make([]atomic.Bool, n)
	sent := make([]int64, n)
	state := make([]task, n)
	lat := make([]uint32, events/64+2)
	var nlat, done atomic.Int64
	finished := make(chan struct{})
	base := time.Now()
	now := func() int64 { return int64(time.Since(base)) + 1 }

	ch := make([]chan struct{}, n)
	var ready sync.WaitGroup
	ready.Add(n)
	for i := range ch {
		ch[i] = make(chan struct{}, 1)
		go func(i int) {
			ready.Done()
			for range ch[i] {
				t := &state[i]
				t.count++
				t.acc = (t.acc^uint64(i))*0x100000001b3 + t.count
				if s := sent[i]; s != 0 {
					lat[nlat.Add(1)-1] = uint32(now() - s)
				}
				busy[i].Store(false)
				if done.Add(1) == events {
					close(finished)
				}
			}
		}(i)
	}
	ready.Wait()

	runtime.LockOSThread()
	rng := uint64(0x9E3779B97F4A7C15)
	cpu, own := processCPU(), threadCPU()
	start := now()
	next := start
	for m := int64(0); m < events; m++ {
		if interval != 0 {
			next += interval
			for now() < next {
				runtime.Gosched() // lets a woken task run at once
			}
		}
		var i int
		for {
			rng ^= rng << 13
			rng ^= rng >> 7
			rng ^= rng << 17
			i = int(((rng >> 32) * uint64(n)) >> 32)
			if !busy[i].Load() {
				break
			}
			runtime.Gosched()
		}
		busy[i].Store(true)
		if m%64 == 0 {
			sent[i] = now()
		} else {
			sent[i] = 0
		}
		ch[i] <- struct{}{}
	}
	own = threadCPU() - own
	<-finished
	wall := now() - start
	cpu = processCPU() - cpu - own

	total := uint64(0)
	for i := range state {
		total += state[i].count
	}
	if total != uint64(events) {
		fmt.Fprintln(os.Stderr, "lost events")
		os.Exit(1)
	}
	l := lat[:nlat.Load()]
	slices.Sort(l)
	var u syscall.Rusage
	syscall.Getrusage(syscall.RUSAGE_SELF, &u)
	fmt.Printf("%.1f %.1f %d %d %d\n", float64(wall)/float64(events), float64(cpu)/float64(events),
		l[len(l)/2], l[len(l)*99/100], u.Maxrss)
}
