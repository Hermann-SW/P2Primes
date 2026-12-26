## P2Primes

- [lean proof](#lean-proof)
- [lean proof dependent on propext only](#lean-proof-dependent-on-propext-only)
- [traditional proof](#traditional-proof)

With   
```
def f (i : ℕ) : ℕ := i ^ 2 + (i + 1) ^ 2
def t (i : ℕ) : ℕ := i * (i + 1) / 2
```  
If `f (t k)` is a `P_2` almost prime for infinitely many `k : ℕ`, then both `n^2 + (n + 1)^2` and `m^2 + 1` represent infinitely many primes. 

Here `P_2` means having at most two prime factors (counted with multiplicity); see Henryk Iwaniec's 1978 paper [Almost-primes represented by quadratic polynomials](https://doi.org/10.1007/BF01578070), Inventiones Mathematicae 47, 171–188.

### lean proof

Online verification:  
https://live.lean-lang.org/#url=https://raw.githubusercontent.com/Hermann-SW/P2Primes/main/P2Primes.lean

<img width="1159" height="506" alt="image" src="https://github.com/user-attachments/assets/5b308ea5-2661-4071-8e66-ade05cdb9610" />

### lean proof dependent on propext only

Constructive version is much longer, but proof is now only dependent on propext:  
https://live.lean-lang.org/#url=https://raw.githubusercontent.com/Hermann-SW/P2Primes/main/P2PrimesConstructive.lean

<img width="1151" height="593" alt="image" src="https://github.com/user-attachments/assets/0a72cac3-4daf-49bc-a221-ddaaa50f0bed" />

### traditional proof

**Theorem.** Let $f(i) = i^2 + (i + 1)^2$ and $t(i) = i(i + 1)/2$. If $f(t(k))$ is a $P_2$ almost prime ($\Omega(f(t(k))) \le 2$) for infinitely many $k \in \mathbb{N}$, then both $n^2 + (n + 1)^2$ and $m^2 + 1$ represent infinitely many primes.

**Proof.** Write any $k \ge 2$ as $k = 2i + r$ with $i = \lfloor k/2 \rfloor \ge 1$ and $r \in \{0, 1\}$. Checking $r = 0$ and $r = 1$ gives

$$
t(2i + r) = (2i + 1)(i + r).
$$

Let $g(j) = 4j^2 + 1 = 1^2 + (2j)^2$. By the Brahmagupta–Fibonacci identity $(a^2 + b^2)(c^2 + d^2) = (bd - ac)^2 + (ad + bc)^2$ applied to $a = i$, $b = i + 1$, $c = 1$, $d = 2(i + r)$:

$$
bd - ac = 2(i + 1)(i + r) - i = (2i + 1)(i + r) + r = t(k) + r,
$$

$$
ad + bc = 2i(i + r) + (i + 1) = (2i + 1)(i + r) + (1 - r) = t(k) + (1 - r).
$$

Since $\{r, 1 - r\} = \{0, 1\}$, we obtain

$$
f(i) \cdot g(i + r) = \bigl(t(k) + r\bigr)^2 + \bigl(t(k) + (1 - r)\bigr)^2 = t(k)^2 + \bigl(t(k) + 1\bigr)^2 = f(t(k)).
$$

Because $i \ge 1$, both factors exceed $1$ ($f(i) \ge 5$ and $g(i + r) \ge 5$), so $\Omega(f(i)) \ge 1$ and $\Omega(g(i + r)) \ge 1$. Whenever $f(t(k))$ is a $P_2$ almost prime,

$$
\Omega(f(i)) + \Omega(g(i + r)) = \Omega(f(t(k))) \le 2,
$$

which forces $\Omega(f(i)) = \Omega(g(i + r)) = 1$. Thus both

$$
p = f(i) = i^2 + (i + 1)^2 \qquad \text{and} \qquad q = g(i + r) = \bigl(2(i + r)\bigr)^2 + 1
$$

are prime.

Finally, since there are infinitely many such $k \ge 2$, the index $i = \lfloor k/2 \rfloor$ is unbounded, and hence both $p > i$ and $q > i$ take arbitrarily large—therefore infinitely many distinct—prime values. $\blacksquare$

