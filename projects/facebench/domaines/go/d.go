package main

import (
	"encoding/json"
	"fmt"
	"slices"
	"strings"
	"time"
)

func lcg(r uint64) uint64 { return r*6364136223846793005 + 1442695040888963407 }
func report(name string, t time.Time, v int64) {
	fmt.Printf("%s_ms: %d\n%s: %d\n", name, time.Since(t).Milliseconds(), name, v)
}

func fib(n int64) int64 {
	if n < 2 {
		return n
	}
	return fib(n-1) + fib(n-2)
}
func gcd(a, b int64) int64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

type Node struct{ l, r *Node }

func mk(d int) *Node {
	if d == 0 {
		return &Node{}
	}
	return &Node{mk(d - 1), mk(d - 1)}
}
func count(n *Node) int64 {
	if n == nil {
		return 0
	}
	return 1 + count(n.l) + count(n.r)
}

func main() {
	r := uint64(1)
	if time.Now().IsZero() {
		r = 0
	}
	src := make([]int64, 4000000)
	for i := range src {
		r = lcg(r)
		src[i] = int64(r >> 20)
	}
	work := make([]int64, len(src))
	t := time.Now()
	acc := int64(0)
	for k := 0; k < 3; k++ {
		copy(work, src)
		slices.Sort(work)
		acc += work[1000+k]
	}
	report("sort", t, acc)

	const SLOTS, KEYS = 1 << 21, 1 << 20
	keys := make([]uint64, KEYS)
	for i := range keys {
		r = lcg(r)
		keys[i] = (r >> 8) | 1
	}
	tk, tc := make([]uint64, SLOTS), make([]uint64, SLOTS)
	t = time.Now()
	for i := 0; i < 20000000; i++ {
		r = lcg(r)
		key := keys[(r>>33)&(KEYS-1)]
		s := (key * 11400714819323198485) >> 43
		for tk[s] != 0 && tk[s] != key {
			s = (s + 1) & (SLOTS - 1)
		}
		tk[s] = key
		tc[s]++
	}
	acc = 0
	for _, c := range tc {
		acc += int64(c * c)
	}
	report("hash", t, acc)

	text := make([]byte, 1<<26)
	for i := range text {
		r = lcg(r)
		if (r>>33)%6 == 0 {
			text[i] = ' '
		} else {
			text[i] = 'a' + byte((r>>40)%26)
		}
	}
	t = time.Now()
	words, n, h, mix := int64(0), 0, uint64(14695981039346656037), uint64(0)
	for _, c := range text {
		if c == ' ' {
			if n > 0 {
				words++
				mix += h
			}
			n, h = 0, 14695981039346656037
		} else {
			n++
			h = (h ^ uint64(c)) * 1099511628211
		}
	}
	report("split", t, words+int64(mix>>32))

	var b strings.Builder
	for i := 0; i < 200000; i++ {
		r = lcg(r)
		fmt.Fprintf(&b, "{\"id\":%d,\"v\":%d,\"name\":\"abc\"}\n", i, r>>50)
	}
	js := b.String()
	t = time.Now()
	acc = 0
	for _, line := range strings.Split(strings.TrimSuffix(js, "\n"), "\n") {
		// the same field search as in the C and Rust programs
		at := strings.Index(line, "\"v\":") + 4
		v := int64(0)
		for ; line[at] >= '0' && line[at] <= '9'; at++ {
			v = v*10 + int64(line[at]-'0')
		}
		acc += v
	}
	report("json", t, acc)

	t = time.Now()
	acc = 0
	for _, line := range strings.Split(strings.TrimSuffix(js, "\n"), "\n") {
		var row struct {
			ID   int64  `json:"id"`
			V    int64  `json:"v"`
			Name string `json:"name"`
		}
		if err := json.Unmarshal([]byte(line), &row); err != nil {
			panic(err)
		}
		acc += row.V
	}
	report("jsonlib", t, acc)

	t = time.Now()
	acc = 0
	for k := 0; k < 40; k++ {
		acc += count(mk(16))
	}
	report("tree", t, acc)

	t = time.Now()
	report("fib", t, fib(34+int64(r>>63)/2+1))

	t = time.Now()
	acc = 0
	for i := int64(1); i < 3000000; i++ {
		acc += gcd(i*7919+int64(r>>60), 1000003+i)
	}
	report("gcd", t, acc)
}
