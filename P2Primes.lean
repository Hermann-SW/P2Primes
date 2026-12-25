import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace P2Primes

def f (i : ℕ) : ℕ := i ^ 2 + (i + 1) ^ 2
def g (i : ℕ) : ℕ := 4 * i ^ 2 + 1
def t (i : ℕ) : ℕ := i * (i + 1) / 2

/-- A positive natural number is a `P_2` almost prime if it has at most 2 prime factors
    counted with multiplicity (`Ω(n) ≤ 2`). -/
def IsP2 (n : ℕ) : Prop :=
  n ≠ 0 ∧ n.primeFactorsList.length ≤ 2

lemma t_even (i : ℕ) : t (2 * i) = i * (2 * i + 1) := by
  unfold t
  have h : 2 * i * (2 * i + 1) = 2 * (i * (2 * i + 1)) := by ring
  rw [h]
  exact Nat.mul_div_cancel_left _ (by decide)

lemma t_odd (i : ℕ) : t (2 * i + 1) = (2 * i + 1) * (i + 1) := by
  unfold t
  have h : (2 * i + 1) * (2 * i + 1 + 1) = 2 * ((2 * i + 1) * (i + 1)) := by ring
  rw [h]
  exact Nat.mul_div_cancel_left _ (by decide)

lemma f_t_even (i : ℕ) : f (t (2 * i)) = f i * g i := by
  rw [t_even]
  unfold f g
  ring

lemma f_t_odd (i : ℕ) : f (t (2 * i + 1)) = f i * g (i + 1) := by
  rw [t_odd]
  unfold f g
  ring

lemma t_mono {a b : ℕ} (h : a ≤ b) : t a ≤ t b := by
  unfold t
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

lemma f_mono {a b : ℕ} (h : a ≤ b) : f a ≤ f b := by
  unfold f
  nlinarith

lemma prime_of_primeFactorsList_length_eq_one {n : ℕ} (hn : n ≠ 0)
    (hlen : n.primeFactorsList.length = 1) : Nat.Prime n := by
  match h : n.primeFactorsList with
  | [] =>
    rw [h] at hlen
    simp only [List.length_nil] at hlen
    omega
  | [p] =>
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList (by rw [h]; simp)
    have hprod : p = n := by
      have h1 := Nat.prod_primeFactorsList hn
      rw [h] at h1
      simpa using h1
    rwa [← hprod]
  | _ :: _ :: _ =>
    rw [h] at hlen
    simp only [List.length_cons] at hlen
    omega

lemma primes_of_isP2_mul {a b : ℕ} (h : IsP2 (a * b)) (ha : 1 < a) (hb : 1 < b) :
    Nat.Prime a ∧ Nat.Prime b := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hperm := Nat.perm_primeFactorsList_mul ha0 hb0
  have hsum : (a * b).primeFactorsList.length =
      a.primeFactorsList.length + b.primeFactorsList.length := by
    rw [hperm.length_eq, List.length_append]
  have ha_pos : 1 ≤ a.primeFactorsList.length := by
    have hne := (Nat.primeFactorsList_ne_nil a).mpr ha
    cases hlist : a.primeFactorsList with
    | nil => exact absurd hlist hne
    | cons _ _ =>
      simp only [List.length_cons]
      omega
  have hb_pos : 1 ≤ b.primeFactorsList.length := by
    have hne := (Nat.primeFactorsList_ne_nil b).mpr hb
    cases hlist : b.primeFactorsList with
    | nil => exact absurd hlist hne
    | cons _ _ =>
      simp only [List.length_cons]
      omega
  have hle : (a * b).primeFactorsList.length ≤ 2 := h.2
  have ha_one : a.primeFactorsList.length = 1 := by omega
  have hb_one : b.primeFactorsList.length = 1 := by omega
  exact ⟨prime_of_primeFactorsList_length_eq_one ha0 ha_one,
         prime_of_primeFactorsList_length_eq_one hb0 hb_one⟩

lemma primes_of_isP2_f_t {k : ℕ} (hk : 2 ≤ k) (hP2 : IsP2 (f (t k))) :
    ∃ n m : ℕ,
      k / 2 ≤ n ∧ k / 2 ≤ m ∧
      Nat.Prime (n ^ 2 + (n + 1) ^ 2) ∧
      Nat.Prime (m ^ 2 + 1) := by
  set i := k / 2 with hi_def
  have hi : 1 ≤ i := by omega
  have hfi : 1 < f i := by unfold f; nlinarith
  have hmod : k = 2 * i ∨ k = 2 * i + 1 := by omega
  rcases hmod with hk_eq | hk_eq
  · rw [hk_eq, f_t_even] at hP2
    have hgi : 1 < g i := by unfold g; nlinarith
    obtain ⟨hp1, hp2⟩ := primes_of_isP2_mul hP2 hfi hgi
    refine ⟨i, 2 * i, le_rfl, by omega, hp1, ?_⟩
    have hge : g i = (2 * i) ^ 2 + 1 := by unfold g; ring
    rwa [← hge]
  · rw [hk_eq, f_t_odd] at hP2
    have hgi : 1 < g (i + 1) := by unfold g; nlinarith
    obtain ⟨hp1, hp2⟩ := primes_of_isP2_mul hP2 hfi hgi
    refine ⟨i, 2 * (i + 1), le_rfl, by omega, hp1, ?_⟩
    have hge : g (i + 1) = (2 * (i + 1)) ^ 2 + 1 := by unfold g; ring
    rwa [← hge]

/-- Main theorem (index-set form): if `f (t k)` is a `P_2` almost prime for infinitely many
    `k : ℕ`, then both `n^2 + (n + 1)^2` and `m^2 + 1` represent infinitely many primes. -/
theorem infinitely_many_primes_from_P2
    (hinf : { k : ℕ | IsP2 (f (t k)) }.Infinite) :
    { p : ℕ | Nat.Prime p ∧ ∃ n : ℕ, p = n ^ 2 + (n + 1) ^ 2 }.Infinite ∧
    { q : ℕ | Nat.Prime q ∧ ∃ m : ℕ, q = m ^ 2 + 1 }.Infinite := by
  rw [Set.infinite_iff_exists_gt] at hinf
  constructor
  · rw [Set.infinite_iff_exists_gt]
    intro B
    obtain ⟨k, hkP2, hkgt⟩ := hinf (2 * B + 2)
    obtain ⟨n, _, hn_ge, _, hpn, _⟩ := primes_of_isP2_f_t (by omega) hkP2
    have hBn : B < n := by omega
    have hn1 : 1 ≤ n := by omega
    refine ⟨n ^ 2 + (n + 1) ^ 2, ⟨hpn, n, rfl⟩, ?_⟩
    nlinarith
  · rw [Set.infinite_iff_exists_gt]
    intro B
    obtain ⟨k, hkP2, hkgt⟩ := hinf (2 * B + 2)
    obtain ⟨_, m, _, hm_ge, _, hqm⟩ := primes_of_isP2_f_t (by omega) hkP2
    have hBm : B < m := by omega
    have hm1 : 1 ≤ m := by omega
    refine ⟨m ^ 2 + 1, ⟨hqm, m, rfl⟩, ?_⟩
    nlinarith

/-- Value-set form: if the set of `P_2` values of `f (t k)` is infinite, then both
    `n^2 + (n + 1)^2` and `m^2 + 1` represent infinitely many primes. -/
theorem infinitely_many_primes_from_P2_values
    (hinf : { x : ℕ | IsP2 x ∧ ∃ k : ℕ, x = f (t k) }.Infinite) :
    { p : ℕ | Nat.Prime p ∧ ∃ n : ℕ, p = n ^ 2 + (n + 1) ^ 2 }.Infinite ∧
    { q : ℕ | Nat.Prime q ∧ ∃ m : ℕ, q = m ^ 2 + 1 }.Infinite := by
  apply infinitely_many_primes_from_P2
  rw [Set.infinite_iff_exists_gt] at hinf ⊢
  intro K
  obtain ⟨x, ⟨hxP2, k, rfl⟩, hxgt⟩ := hinf (f (t K))
  refine ⟨k, hxP2, ?_⟩
  by_contra hle
  have h1 : k ≤ K := by omega
  have h2 : f (t k) ≤ f (t K) := f_mono (t_mono h1)
  omega

end P2Primes

#print axioms P2Primes.infinitely_many_primes_from_P2
#print axioms P2Primes.infinitely_many_primes_from_P2_values
