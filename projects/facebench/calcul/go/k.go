// GOAMD64=v3 go build -o kg k.go
package main

import (
	"fmt"
	"time"
)

//go:noinline
func dot(a, b []int64) int64 {
	var s int64
	for i := 0; i < len(a); i++ {
		s += a[i] * b[i]
	}
	return s
}

//go:noinline
func matmul(c, a, b []float64, n int) {
	for i := 0; i < n; i++ {
		for k := 0; k < n; k++ {
			x := a[i*n+k]
			for j := 0; j < n; j++ {
				c[i*n+j] += x * b[k*n+j]
			}
		}
	}
}

//go:noinline
func gather(a []int64, idx []uint32) int64 {
	var s int64
	for i := 0; i < len(idx); i++ {
		s += a[idx[i]]
	}
	return s
}

//go:noinline
func hist(h, keys []uint32) {
	for i := 0; i < len(keys); i++ {
		h[keys[i]&65535]++
	}
}

//go:noinline
func collatz(lo, hi int64) int64 {
	var total int64
	for i := lo; i < hi; i++ {
		x := i
		for k := 0; k < 1000; k++ {
			if x == 1 {
				break
			}
			if x%2 == 0 {
				x = x / 2
			} else {
				x = 3*x + 1
			}
			total++
		}
	}
	return total
}

func main() {
	var seed int64
	if time.Now().UnixNano() > 0 {
		seed = 1
	}
	const n = 65536
	a, b := make([]int64, n), make([]int64, n)
	idx, h := make([]uint32, n), make([]uint32, n)
	x, y, z := make([]float64, n), make([]float64, n), make([]float64, n)
	r := uint64(seed)
	for i := 0; i < n; i++ {
		r = r*6364136223846793005 + 1442695040888963407
		a[i] = int64(r >> 40)
		b[i] = int64(r >> 50)
		idx[i] = uint32((r >> 33) & 65535)
		x[i] = float64(int64(r >> 60))
		y[i] = float64(int64(r >> 61))
	}
	t := time.Now()
	var acc int64
	for k := 0; k < 2000; k++ {
		acc += dot(a, b)
		a[k]++
	}
	fmt.Println("dot_ms", time.Since(t).Milliseconds())
	fmt.Println("dot", acc)
	t = time.Now()
	for k := 0; k < 4; k++ {
		matmul(z, x, y, 256)
	}
	fmt.Println("matmul_ms", time.Since(t).Milliseconds())
	fmt.Println("matmul", int64(z[1234]))
	t = time.Now()
	var g int64
	for k := 0; k < 2000; k++ {
		g += gather(a, idx)
		a[k]++
	}
	fmt.Println("gather_ms", time.Since(t).Milliseconds())
	fmt.Println("gather", g)
	t = time.Now()
	for k := 0; k < 2000; k++ {
		hist(h, idx)
		idx[k]++
	}
	fmt.Println("hist_ms", time.Since(t).Milliseconds())
	fmt.Println("hist", h[77])
	t = time.Now()
	c := collatz(seed, 1000000+seed)
	fmt.Println("collatz_ms", time.Since(t).Milliseconds())
	fmt.Println("collatz", c)
}
