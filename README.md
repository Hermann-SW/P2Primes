## P2Primes

With   
```
def f (i : ℕ) : ℕ := i ^ 2 + (i + 1) ^ 2
def g (i : ℕ) : ℕ := 4 * i ^ 2 + 1
def t (i : ℕ) : ℕ := i * (i + 1) / 2
```  
If `f (t k)` is a `P_2` almost prime for infinitely many `k : ℕ`, then both `n^2 + (n + 1)^2` and `m^2 + 1` represent infinitely many primes. 

Online verification:  
https://live.lean-lang.org/#url=https://raw.githubusercontent.com/Hermann-SW/P2Primes/main/P2Primes.lean
