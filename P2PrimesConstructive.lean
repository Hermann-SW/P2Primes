namespace P2PrimesConstructive

def f (i : Nat) : Nat := i ^ 2 + (i + 1) ^ 2
def g (i : Nat) : Nat := 4 * i ^ 2 + 1
def t (i : Nat) : Nat := i * (i + 1) / 2

/-- A natural number is prime if it is at least 2 and has no nontrivial factorization. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, a * b = p → a = 1 ∨ b = 1

/-- A positive natural number is a `P_2` almost prime (`Ω(n) ≤ 2`) if it cannot be
    written as a product of three factors each greater than 1. -/
def IsP2 (n : Nat) : Prop :=
  n ≠ 0 ∧ ∀ a b c : Nat, 1 < a → 1 < b → 1 < c → a * b * c ≠ n

private theorem sq_eq (n : Nat) : n ^ 2 = n * n := by
  rw [Nat.pow_succ n 1, Nat.pow_succ n 0, Nat.pow_zero n, Nat.one_mul n]

private theorem two_mul (n : Nat) : 2 * n = n + n := by
  rw [Nat.succ_mul 1 n, Nat.one_mul]

private theorem le_sq (n : Nat) : n ≤ n ^ 2 := by
  rw [sq_eq]
  cases n with
  | zero => exact Nat.le_refl 0
  | succ k =>
    rw [Nat.mul_succ]
    exact Nat.le_add_left (k + 1) ((k + 1) * k)

private theorem mul_sq (x y : Nat) : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by
  rw [sq_eq (x * y), sq_eq x, sq_eq y]
  rw [Nat.mul_assoc x y (x * y), ← Nat.mul_assoc y x y,
      Nat.mul_comm y x, Nat.mul_assoc x y y, ← Nat.mul_assoc x x (y * y)]

private theorem add_sq (x y : Nat) : (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by
  rw [sq_eq (x + y), sq_eq x, sq_eq y, Nat.add_mul, Nat.mul_add, Nat.mul_add,
      Nat.mul_comm y x, two_mul (x * y), Nat.add_assoc (x * x) (x * y) (x * y + y * y),
      ← Nat.add_assoc (x * y) (x * y) (y * y), ← Nat.add_assoc (x * x) (x * y + x * y) (y * y)]

private theorem g_eq (x : Nat) : g x = (2 * x) ^ 2 + 1 := by
  unfold g
  rw [mul_sq 2 x]

private theorem add_rearr (A B C U T : Nat) :
    U + ((B + (T + (A + A))) + C) = ((A + B) + C) + ((U + T) + A) := by
  calc
    U + ((B + (T + (A + A))) + C)
        = (U + (B + (T + (A + A)))) + C := by
          rw [← Nat.add_assoc U (B + (T + (A + A))) C]
    _ = ((U + B) + (T + (A + A))) + C := by
          rw [← Nat.add_assoc U B (T + (A + A))]
    _ = ((B + U) + (T + (A + A))) + C := by
          rw [Nat.add_comm U B]
    _ = (B + (U + (T + (A + A)))) + C := by
          rw [Nat.add_assoc B U (T + (A + A))]
    _ = (B + ((U + T) + (A + A))) + C := by
          rw [← Nat.add_assoc U T (A + A)]
    _ = (B + (((U + T) + A) + A)) + C := by
          rw [← Nat.add_assoc (U + T) A A]
    _ = (B + (A + ((U + T) + A))) + C := by
          rw [Nat.add_comm ((U + T) + A) A]
    _ = ((B + A) + ((U + T) + A)) + C := by
          rw [← Nat.add_assoc B A ((U + T) + A)]
    _ = ((A + B) + ((U + T) + A)) + C := by
          rw [Nat.add_comm B A]
    _ = (A + B) + (((U + T) + A) + C) := by
          rw [Nat.add_assoc (A + B) ((U + T) + A) C]
    _ = (A + B) + (C + ((U + T) + A)) := by
          rw [Nat.add_comm ((U + T) + A) C]
    _ = ((A + B) + C) + ((U + T) + A) := by
          rw [← Nat.add_assoc (A + B) C ((U + T) + A)]

private theorem brahmagupta (a b c d u : Nat) (h : b * d = u + a * c) :
    u ^ 2 + (a * d + b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  have h1 : (b * d) ^ 2 = u ^ 2 + 2 * (u * (a * c)) + (a * c) ^ 2 := by
    rw [h, add_sq]
  have h2 : (a * d) * (b * c) = u * (a * c) + (a * c) ^ 2 := by
    have hswap : (a * d) * (b * c) = (b * d) * (a * c) := by
      rw [Nat.mul_assoc a d (b * c), ← Nat.mul_assoc d b c,
          Nat.mul_comm d b, ← Nat.mul_assoc a (b * d) c,
          Nat.mul_comm a (b * d), Nat.mul_assoc (b * d) a c]
    rw [hswap, h, Nat.add_mul, sq_eq]
  have h3 : (a * d + b * c) ^ 2 = (a * d) ^ 2 + 2 * ((a * d) * (b * c)) + (b * c) ^ 2 :=
    add_sq (a * d) (b * c)
  have h4 : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      (a * c) ^ 2 + (a * d) ^ 2 + (b * c) ^ 2 + (b * d) ^ 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add,
        ← mul_sq a c, ← mul_sq a d, ← mul_sq b c, ← mul_sq b d,
        ← Nat.add_assoc ((a * c) ^ 2 + (a * d) ^ 2)]
  rw [h3, h2, Nat.mul_add 2 (u * (a * c)) ((a * c) ^ 2), two_mul ((a * c) ^ 2), h4, h1]
  exact add_rearr ((a * c) ^ 2) ((a * d) ^ 2) ((b * c) ^ 2) (u ^ 2) (2 * (u * (a * c)))

theorem t_two_mul_add (i r : Nat) (hr : r = 0 ∨ r = 1) :
    t (2 * i + r) = (2 * i + 1) * (i + r) := by
  unfold t
  cases hr with
  | inl h0 =>
    rw [h0, Nat.add_zero, Nat.add_zero]
    have h : 2 * i * (2 * i + 1) = 2 * ((2 * i + 1) * i) := by
      rw [Nat.mul_assoc, Nat.mul_comm i (2 * i + 1)]
    rw [h]
    exact Nat.mul_div_cancel_left _ (Nat.zero_lt_succ 1)
  | inr h1 =>
    rw [h1]
    have h2 : 2 * i + 1 + 1 = 2 * (i + 1) := (Nat.mul_succ 2 i).symm
    have h : (2 * i + 1) * (2 * i + 1 + 1) = 2 * ((2 * i + 1) * (i + 1)) := by
      rw [h2, ← Nat.mul_assoc (2 * i + 1) 2 (i + 1),
          Nat.mul_comm (2 * i + 1) 2, Nat.mul_assoc 2 (2 * i + 1) (i + 1)]
    rw [h]
    exact Nat.mul_div_cancel_left _ (Nat.zero_lt_succ 1)

theorem f_t (i r : Nat) (hr : r = 0 ∨ r = 1) :
    f (t (2 * i + r)) = f i * g (i + r) := by
  rw [t_two_mul_add i r hr]
  unfold f
  rw [g_eq, Nat.add_comm ((2 * (i + r)) ^ 2) 1]
  have h1sq : (1 : Nat) ^ 2 = 1 := rfl
  cases hr with
  | inl h0 =>
    rw [h0, Nat.add_zero]
    have hbd : (i + 1) * (2 * i) = (2 * i + 1) * i + i * 1 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_one,
          Nat.mul_comm (2 * i) i, two_mul i, ← Nat.add_assoc]
    have had : i * (2 * i) + (i + 1) * 1 = (2 * i + 1) * i + 1 := by
      rw [Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 * i) i, ← Nat.add_assoc]
    have hbf := brahmagupta i (i + 1) 1 (2 * i) ((2 * i + 1) * i) hbd
    rw [had, h1sq] at hbf
    exact hbf
  | inr h1 =>
    rw [h1]
    have hbd : (i + 1) * (2 * (i + 1)) = ((2 * i + 1) * (i + 1) + 1) + i * 1 := by
      have h2 : 2 * (i + 1) = (2 * i + 1) + 1 := Nat.mul_succ 2 i
      rw [h2, Nat.mul_comm (i + 1) ((2 * i + 1) + 1), Nat.add_mul, Nat.one_mul, Nat.mul_one,
          Nat.add_comm i 1, ← Nat.add_assoc]
    have had : i * (2 * (i + 1)) + (i + 1) * 1 = (2 * i + 1) * (i + 1) := by
      rw [Nat.mul_one, ← Nat.mul_assoc i 2 (i + 1), Nat.mul_comm i 2,
          Nat.add_mul, Nat.one_mul]
    have hbf := brahmagupta i (i + 1) 1 (2 * (i + 1)) ((2 * i + 1) * (i + 1) + 1) hbd
    rw [had, h1sq, Nat.add_comm (((2 * i + 1) * (i + 1) + 1) ^ 2)] at hbf
    exact hbf

private theorem prime_of_isP2_mul_left {a b : Nat}
    (h : IsP2 (a * b)) (ha : 1 < a) (hb : 1 < b) : IsPrime a := by
  refine ⟨ha, fun x y hxy => ?_⟩
  match x, y, hxy with
  | 0, _, hxy =>
    rw [Nat.zero_mul] at hxy
    rw [← hxy] at ha
    cases ha
  | 1, _, _ => exact Or.inl rfl
  | _, 0, hxy =>
    rw [Nat.mul_zero] at hxy
    rw [← hxy] at ha
    cases ha
  | _, 1, _ => exact Or.inr rfl
  | x + 2, y + 2, hxy =>
    exfalso
    exact h.2 (x + 2) (y + 2) b
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le x)))
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le y)))
      hb (by rw [hxy])

theorem primes_of_isP2_mul {a b : Nat} (h : IsP2 (a * b)) (ha : 1 < a) (hb : 1 < b) :
    IsPrime a ∧ IsPrime b :=
  ⟨prime_of_isP2_mul_left h ha hb,
   prime_of_isP2_mul_left (by rw [Nat.mul_comm]; exact h) hb ha⟩

private theorem exists_two_mul_add (k : Nat) :
    ∃ i r : Nat, (r = 0 ∨ r = 1) ∧ k = 2 * i + r := by
  induction k with
  | zero => exact ⟨0, 0, Or.inl rfl, rfl⟩
  | succ k ih =>
    match ih with
    | ⟨i, r, Or.inl h0, hk⟩ =>
      refine ⟨i, 1, Or.inr rfl, ?_⟩
      rw [hk, h0, Nat.add_zero]
    | ⟨i, r, Or.inr h1, hk⟩ =>
      refine ⟨i + 1, 0, Or.inl rfl, ?_⟩
      rw [hk, h1, Nat.add_zero, Nat.mul_succ]

private theorem le_of_two_mul_le : ∀ {a b : Nat}, 2 * a ≤ 2 * b → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | a + 1, 0, h => by
    rw [Nat.mul_zero, Nat.mul_succ] at h
    cases h
  | a + 1, b + 1, h => by
    rw [Nat.mul_succ, Nat.mul_succ] at h
    exact Nat.succ_le_succ (le_of_two_mul_le (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

private theorem lt_of_two_mul_lt {B i r : Nat}
    (hr : r = 0 ∨ r = 1) (h : 2 * B + 2 < 2 * i + r) : B < i := by
  have hr1 : r ≤ 1 := by
    cases hr with
    | inl h0 => rw [h0]; exact Nat.zero_le 1
    | inr h1 => rw [h1]; exact Nat.le_refl 1
  have h1 : 2 * B + 3 ≤ 2 * i + 1 :=
    Nat.le_trans h (Nat.add_le_add (Nat.le_refl (2 * i)) hr1)
  have h2 : 2 * (B + 1) ≤ 2 * i := by
    rw [Nat.mul_succ 2 B]
    exact Nat.le_of_succ_le_succ h1
  exact le_of_two_mul_le h2

theorem primes_of_isP2_f_t {i r : Nat} (hi : 1 ≤ i) (hr : r = 0 ∨ r = 1)
    (hP2 : IsP2 (f (t (2 * i + r)))) :
    ∃ n m : Nat,
      i ≤ n ∧ i ≤ m ∧
      IsPrime (n ^ 2 + (n + 1) ^ 2) ∧
      IsPrime (m ^ 2 + 1) := by
  rw [f_t i r hr] at hP2
  have hfi : 1 < f i := by
    unfold f
    have h1 : 1 ≤ i ^ 2 := Nat.le_trans hi (le_sq i)
    have h2 : 1 ≤ (i + 1) ^ 2 := Nat.le_trans (Nat.le_add_left 1 i) (le_sq (i + 1))
    exact Nat.add_le_add h1 h2
  have hgi : 1 < g (i + r) := by
    unfold g
    have h1 : 1 ≤ (i + r) ^ 2 :=
      Nat.le_trans (Nat.le_trans hi (Nat.le_add_right i r)) (le_sq (i + r))
    have h4 : (i + r) ^ 2 ≤ 4 * (i + r) ^ 2 := by
      rw [Nat.succ_mul 3 ((i + r) ^ 2)]
      exact Nat.le_add_left _ _
    exact Nat.add_le_add (Nat.le_trans h1 h4) (Nat.le_refl 1)
  have ⟨hp1, hp2⟩ := primes_of_isP2_mul hP2 hfi hgi
  refine ⟨i, 2 * (i + r), Nat.le_refl i, ?_, hp1, ?_⟩
  · have h2 : i + r ≤ 2 * (i + r) := by
      rw [two_mul]
      exact Nat.le_add_right _ _
    exact Nat.le_trans (Nat.le_add_right i r) h2
  · rw [← g_eq (i + r)]
    exact hp2

/-- Constructive main theorem: if for every bound `B : Nat` there exists `k > B` such that
    `f (t k)` is a `P_2` almost prime, then both `n^2 + (n + 1)^2` and `m^2 + 1` represent
    arbitrarily large primes (with zero `Classical.choice`). -/
theorem infinitely_many_primes_from_P2
    (hinf : ∀ B : Nat, ∃ k : Nat, B < k ∧ IsP2 (f (t k))) :
    (∀ B : Nat, ∃ p : Nat, B < p ∧ IsPrime p ∧ ∃ n : Nat, p = n ^ 2 + (n + 1) ^ 2) ∧
    (∀ B : Nat, ∃ q : Nat, B < q ∧ IsPrime q ∧ ∃ m : Nat, q = m ^ 2 + 1) := by
  constructor
  all_goals
    intro B
    have ⟨k, hkgt, hkP2⟩ := hinf (2 * B + 2)
    have ⟨i, r, hr, hk_eq⟩ := exists_two_mul_add k
    rw [hk_eq] at hkgt hkP2
    have hBi : B < i := lt_of_two_mul_lt hr hkgt
    have hi : 1 ≤ i := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le B)) hBi
    have ⟨n, m, hn_ge, hm_ge, hpn, hqm⟩ := primes_of_isP2_f_t hi hr hkP2
    first
      | exact ⟨n ^ 2 + (n + 1) ^ 2,
          Nat.le_trans hBi (Nat.le_trans hn_ge (Nat.le_trans (le_sq n) (Nat.le_add_right _ _))),
          hpn, n, rfl⟩
      | exact ⟨m ^ 2 + 1,
          Nat.le_trans hBi (Nat.le_trans hm_ge (Nat.le_trans (le_sq m) (Nat.le_add_right _ _))),
          hqm, m, rfl⟩

end P2PrimesConstructive

#print axioms P2PrimesConstructive.infinitely_many_primes_from_P2
