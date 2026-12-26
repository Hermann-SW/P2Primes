## P2Primes

With   
```
def f (i : ℕ) : ℕ := i ^ 2 + (i + 1) ^ 2
def t (i : ℕ) : ℕ := i * (i + 1) / 2
```  
If `f (t k)` is a `P_2` almost prime for infinitely many `k : ℕ`, then both `n^2 + (n + 1)^2` and `m^2 + 1` represent infinitely many primes. 

Online verification:  
https://live.lean-lang.org/#url=https://raw.githubusercontent.com/Hermann-SW/P2Primes/main/P2Primes.lean

<img width="1159" height="506" alt="image" src="https://github.com/user-attachments/assets/5b308ea5-2661-4071-8e66-ade05cdb9610" />

Constructive version is longer, but proof is not dependent on Classical.choice anymore:  
https://live.lean-lang.org/#url=https://raw.githubusercontent.com/Hermann-SW/P2Primes/main/P2PrimesConstructive.lean

