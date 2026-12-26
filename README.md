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


Constructive version is much longer, but proof is now only dependent on propext:  
https://live.lean-lang.org/#url=https://raw.githubusercontent.com/Hermann-SW/P2Primes/main/P2PrimesConstructive.lean

<img width="1151" height="593" alt="image" src="https://github.com/user-attachments/assets/0a72cac3-4daf-49bc-a221-ddaaa50f0bed" />

