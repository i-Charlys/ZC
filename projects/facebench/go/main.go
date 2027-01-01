// Go: plain `go build` with GOAMD64=v3. Same modes as c/bench.c.
package main

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"math/bits"
	"os"
	"slices"
	"strconv"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
	"unsafe"
)

const (
	CHUNK = 65536
	NC    = 600
	NT    = 10
)

var word = []byte("ERROR")

func mapFile(path string) []byte {
	f, err := os.Open(path)
	if err != nil {
		panic(err)
	}
	st, _ := f.Stat()
	d, err := syscall.Mmap(int(f.Fd()), 0, int(st.Size()), syscall.PROT_READ, syscall.MAP_SHARED)
	if err != nil {
		panic(err)
	}
	return d
}

// chunk i holds the lines that start in [i*CHUNK, (i+1)*CHUNK)
func start(d []byte, i int) int {
	if i == 0 {
		return 0
	}
	at := i*CHUNK - 1
	if at >= len(d) {
		return len(d)
	}
	q := bytes.IndexByte(d[at:], '\n')
	if q < 0 {
		return len(d)
	}
	return at + q + 1
}

// run f(worker, i) for i in [0, n) on `threads` goroutines
func par(threads, n int, f func(w, i int)) {
	var next atomic.Int64
	var wg sync.WaitGroup
	for w := 0; w < threads; w++ {
		wg.Add(1)
		go func(w int) {
			defer wg.Done()
			for {
				i := int(next.Add(1)) - 1
				if i >= n {
					return
				}
				f(w, i)
			}
		}(w)
	}
	wg.Wait()
}

type Top struct {
	lat [NT]uint32
	off [NT]uint64
}

func emptyTop() (t Top) {
	for i := range t.off {
		t.off[i] = ^uint64(0)
	}
	return
}
func (t *Top) add(lat uint32, off uint64) {
	if lat < t.lat[NT-1] || (lat == t.lat[NT-1] && off >= t.off[NT-1]) {
		return
	}
	i := NT - 1
	for i > 0 && (lat > t.lat[i-1] || (lat == t.lat[i-1] && off < t.off[i-1])) {
		t.lat[i], t.off[i] = t.lat[i-1], t.off[i-1]
		i--
	}
	t.lat[i], t.off[i] = lat, off
}
func mergeTop(out, a, b *Top) {
	i, j := 0, 0
	for k := 0; k < NT; k++ {
		if a.lat[i] > b.lat[j] || (a.lat[i] == b.lat[j] && a.off[i] <= b.off[j]) {
			out.lat[k], out.off[k] = a.lat[i], a.off[i]
			i++
		} else {
			out.lat[k], out.off[k] = b.lat[j], b.off[j]
			j++
		}
	}
}

// "ts LEVEL status latency ..."
func parse(l []byte) (int, uint32) {
	p := 0
	for sp := 0; sp < 2 && p < len(l); p++ {
		if l[p] == ' ' {
			sp++
		}
	}
	var s, lat uint32
	for ; p < len(l) && l[p] != ' '; p++ {
		s = s*10 + uint32(l[p]-'0')
	}
	p++
	for ; p < len(l) && l[p] != ' '; p++ {
		lat = lat*10 + uint32(l[p]-'0')
	}
	return int(s % NC), lat
}
func lines(d []byte, lo, hi int, f func(at int, l []byte)) {
	for at := lo; at < hi; {
		e := bytes.IndexByte(d[at:hi], '\n')
		if e < 0 {
			e = hi
		} else {
			e += at
		}
		f(at, d[at:e])
		at = e + 1
	}
}

// ---- ordinary use: one full parallel pass per question ----
type pad struct {
	c     uint64
	codes [NC]uint64
	top   Top
	_     [64]byte
}

func qCount(d []byte, nch int) (c uint64) {
	var per [4]pad
	par(4, nch, func(w, i int) { per[w].c += uint64(bytes.Count(d[start(d, i):start(d, i+1)], word)) })
	for _, p := range per {
		c += p.c
	}
	return
}
func qCodes(d []byte, nch int) (codes [NC]uint64) {
	var per [4]pad
	par(4, nch, func(w, i int) {
		lines(d, start(d, i), start(d, i+1), func(_ int, l []byte) { s, _ := parse(l); per[w].codes[s]++ })
	})
	for _, p := range per {
		for i, v := range p.codes {
			codes[i] += v
		}
	}
	return
}
func qTop(d []byte, nch int) Top {
	var per [4]pad
	for w := range per {
		per[w].top = emptyTop()
	}
	par(4, nch, func(w, i int) {
		lines(d, start(d, i), start(d, i+1), func(at int, l []byte) { _, lat := parse(l); per[w].top.add(lat, uint64(at)) })
	})
	out := emptyTop()
	for w := range per {
		var m Top
		mergeTop(&m, &out, &per[w].top)
		out = m
	}
	return out
}
func qDiff(a, b []byte) int {
	const B = 1 << 20
	var best atomic.Int64
	best.Store(int64(len(a)))
	par(4, (len(a)+B-1)/B, func(_, k int) {
		lo := k * B
		hi := min(lo+B, len(a))
		if int64(lo) >= best.Load() || bytes.Equal(a[lo:hi], b[lo:hi]) {
			return
		}
		i := lo
		for a[i] == b[i] {
			i++
		}
		for {
			cur := best.Load()
			if int64(i) >= cur || best.CompareAndSwap(cur, int64(i)) {
				return
			}
		}
	})
	return int(best.Load())
}

// ---- the same thing as a tree of partial answers ----
const P = uint64(1)<<61 - 1
const R = uint64(0x123456789abcdef)

func mulm(a, b uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	r := lo&P + (hi<<3 | lo>>61)
	if r >= P {
		r -= P
	}
	return r
}
func addm(a, b uint64) uint64 {
	r := a + b
	if r >= P {
		r -= P
	}
	return r
}
func powm(a uint64, e int) uint64 {
	r := uint64(1)
	for e != 0 {
		if e&1 != 0 {
			r = mulm(r, a)
		}
		a = mulm(a, a)
		e >>= 1
	}
	return r
}

type Node struct {
	b, r, errors uint64
	codes        [NC]uint32
	top          Top
}

func leaf(m *Node, d []byte, lo, hi int) {
	p := d[lo:hi]
	var h0, h1, h2, h3 uint64
	r4 := powm(R, 4)
	i := 0
	for ; i+16 <= len(p); i += 16 {
		w := p[i : i+16 : i+16]
		h0 = addm(mulm(h0, r4), uint64(binary.LittleEndian.Uint32(w))+1)
		h1 = addm(mulm(h1, r4), uint64(binary.LittleEndian.Uint32(w[4:]))+1)
		h2 = addm(mulm(h2, r4), uint64(binary.LittleEndian.Uint32(w[8:]))+1)
		h3 = addm(mulm(h3, r4), uint64(binary.LittleEndian.Uint32(w[12:]))+1)
	}
	b := addm(mulm(addm(mulm(addm(mulm(h0, R), h1), R), h2), R), h3)
	for ; i < len(p); i++ {
		b = addm(mulm(b, R), uint64(p[i])+1)
	}
	m.b, m.r = b, powm(R, len(p))
	m.errors = uint64(bytes.Count(p, word))
	m.codes = [NC]uint32{}
	m.top = emptyTop()
	lines(d, lo, hi, func(at int, l []byte) {
		s, lat := parse(l)
		m.codes[s]++
		m.top.add(lat, uint64(at))
	})
}
func join(o, a, b *Node) {
	o.b, o.r = addm(mulm(a.b, b.r), b.b), mulm(a.r, b.r)
	o.errors = a.errors + b.errors
	for i := range o.codes {
		o.codes[i] = a.codes[i] + b.codes[i]
	}
	mergeTop(&o.top, &a.top, &b.top)
}
func build(t []Node, L int, d []byte, nch, threads int) {
	par(threads, L, func(_, i int) {
		if i < nch {
			leaf(&t[L+i], d, start(d, i), start(d, i+1))
		} else {
			leaf(&t[L+i], d, len(d), len(d))
		}
	})
	for i := L - 1; i > 0; i-- {
		join(&t[i], &t[2*i], &t[2*i+1])
	}
}
func update(t []Node, L int, d []byte, pos int) {
	i := pos / CHUNK
	if pos < start(d, i) {
		i--
	}
	leaf(&t[L+i], d, start(d, i), start(d, i+1))
	for j := (L + i) / 2; j > 0; j /= 2 {
		join(&t[j], &t[2*j], &t[2*j+1])
	}
}
func diff(x, y []Node, L int, a, b []byte) int {
	same := func(j int) bool { return x[j].b == y[j].b && x[j].r == y[j].r }
	if same(1) {
		return len(a)
	}
	j := 1
	for j < L {
		j *= 2
		if same(j) {
			j++
		}
	}
	i := start(a, j-L)
	for a[i] == b[i] {
		i++
	}
	return i
}

func show(tag string, errors uint64, codes *[NC]uint64, t *Top) {
	fmt.Printf("res %s errors %d\nres %s codes", tag, errors, tag)
	for i, c := range codes {
		if c != 0 {
			fmt.Printf(" %d:%d", i, c)
		}
	}
	fmt.Printf("\nres %s top", tag)
	for i := 0; i < NT; i++ {
		fmt.Printf(" %d@%d", t.lat[i], t.off[i])
	}
	fmt.Println()
}
func showNode(tag string, m *Node) {
	var codes [NC]uint64
	for i, v := range m.codes {
		codes[i] = uint64(v)
	}
	show(tag, m.errors, &codes, &m.top)
	fmt.Printf("res %s root %016x\n", tag, m.b)
}
func med(v []float64) float64 { slices.Sort(v); return v[len(v)/2] }
func ms(t time.Time) float64  { return float64(time.Since(t).Nanoseconds()) / 1e6 }

func main() {
	mode := os.Args[1]
	a := mapFile(os.Args[2])
	n := len(a)
	nch := (n + CHUNK - 1) / CHUNK
	L := 1
	for L < nch {
		L *= 2
	}
	if mode == "cold-count" {
		fmt.Println(qCount(a, nch))
		return
	}
	if mode == "cold-tree" {
		t := make([]Node, 2*L)
		build(t, L, a, nch, 4)
		fmt.Println(t[1].errors)
		return
	}
	b := mapFile(os.Args[3])
	warm := 0
	for i := 0; i < n; i += 4096 {
		warm += int(a[i]) + int(b[i])
	}
	if warm == 1 {
		fmt.Println()
	}
	if mode == "scan" {
		var v [4][]float64
		var c uint64
		var codes [NC]uint64
		var top Top
		at := 0
		for k := 0; k < 7; k++ {
			t := time.Now()
			c = qCount(a, nch)
			v[0] = append(v[0], ms(t))
			t = time.Now()
			codes = qCodes(a, nch)
			v[1] = append(v[1], ms(t))
			t = time.Now()
			top = qTop(a, nch)
			v[2] = append(v[2], ms(t))
			t = time.Now()
			at = qDiff(a, b)
			v[3] = append(v[3], ms(t))
		}
		show("old", c, &codes, &top)
		fmt.Println("res diff", at)
		codes2, top2 := qCodes(b, nch), qTop(b, nch)
		show("new", qCount(b, nch), &codes2, &top2)
		fmt.Printf("time count %.3f\ntime codes %.3f\ntime top %.3f\ntime diff %.3f\n", med(v[0]), med(v[1]), med(v[2]), med(v[3]))
	} else if mode == "tree" {
		pos, _ := strconv.Atoi(os.Args[4])
		threads, _ := strconv.Atoi(os.Args[5])
		x, y := make([]Node, 2*L), make([]Node, 2*L)
		var bv, uv, dv []float64
		for k := 0; k < 5; k++ {
			t := time.Now()
			build(x, L, a, nch, threads)
			bv = append(bv, ms(t))
		}
		copy(y, x)
		for k := 0; k < 101; k++ {
			update(y, L, a, pos)
			t := time.Now()
			update(y, L, b, pos)
			uv = append(uv, ms(t))
		}
		at := 0
		for k := 0; k < 101; k++ {
			t := time.Now()
			at = diff(x, y, L, a, b)
			dv = append(dv, ms(t))
		}
		showNode("old", &x[1])
		showNode("new", &y[1])
		fmt.Println("res diff", at)
		fmt.Printf("time build %.3f\ntime update %.4f\ntime diff %.4f\nmem tree_MB %.1f\n", med(bv), med(uv), med(dv), float64(2*L)*float64(unsafe.Sizeof(Node{}))/1e6)
	}
}
