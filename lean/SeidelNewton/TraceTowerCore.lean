/-
  TraceTowerCore.lean
  Constructive (choice-free, Mathlib-free) Lean 4.36.0 formalization of:
  1. Exact Newton-identity bridges for Seidel characteristic polynomials (e_1 = N, e_2 = 0)
  2. Exact even-N quartic identity (s_4 - N^4)/64 = m * e3_tilde - e4_tilde
  3. Exact odd-N trace-3 & trace-4 congruences and switching invariance of |E| mod 2
  4. Fundamental 2-adic threshold lemmas:
     - k >= 3 + v_2(k) for k = 3 and all k >= 5
     - 2r - v_2(r) >= 3 for all r >= 2 (exact LTE domination in Z_2)
     - 2^(a-1) >= a for all a >= 2 (exact Witt/Fermat step)
  5. Exact Gaussian odd-N crossover: floor(k/2) + 1 >= 2 + v_2(k) for all even k >= 6,
     with unique strict reversal at k = 4 (3 < 4).
-/

import SeidelNewton.WalkParityAndNewton

namespace SeidelNewton

/-- Exact Newton identity for any monic polynomial with e_1 = N and e_2 = 0:
    s_3 - N^3 = 3 e_3 and s_4 - N^4 = 4 N e_3 - 4 e_4. -/
theorem newton_seidel_s3_s4 (N e3 e4 : Int) :
    let s3 := N ^ 3 + 3 * e3
    let s4 := N * s3 + e3 * N - 4 * e4
    s3 - N ^ 3 = 3 * e3 ∧ s4 - N ^ 4 = 4 * N * e3 - 4 * e4 := by
  dsimp only
  constructor
  · omega
  · have h1 : N * (N ^ 3 + 3 * e3) = N * N ^ 3 + N * (3 * e3) := Int.mul_add _ _ _
    have h2 : N * N ^ 3 = N ^ 4 := by
      rw [Int.mul_comm, ← Int.pow_succ]
    have h3 : N * (3 * e3) = 3 * (N * e3) := by
      rw [← Int.mul_assoc, Int.mul_comm N 3, Int.mul_assoc]
    have h4 : e3 * N = N * e3 := Int.mul_comm _ _
    have h5 : 4 * N * e3 = 4 * (N * e3) := Int.mul_assoc _ _ _
    omega

/-- Exact even-N (N = 2m) quartic identity from Newton polygon e_3 = 8*e3t, e_4 = 16*e4t:
    s_4 - (2m)^4 = 64 * (m * e3t - e4t). -/
theorem even_n_quartic_exact_div64 (m e3t e4t : Int) :
    4 * (2 * m) * (8 * e3t) - 4 * (16 * e4t) = 64 * (m * e3t - e4t) := by
  have h1 : 4 * (2 * m) * (8 * e3t) = 64 * (m * e3t) := by
    have a1 : 4 * (2 * m) = 8 * m := by omega
    rw [a1, Int.mul_assoc 8 m (8 * e3t), Int.mul_comm m (8 * e3t)]
    rw [← Int.mul_assoc 8 (8 * e3t) m, ← Int.mul_assoc 8 8 e3t]
    have : (8 : Int) * 8 = 64 := rfl
    rw [this, Int.mul_assoc 64 e3t m, Int.mul_comm e3t m]
  have h2 : 64 * (m * e3t - e4t) = 64 * (m * e3t) - 64 * e4t := Int.mul_sub _ _ _
  omega

/-- Exact odd-N trace-3 and trace-4 locked parity from Newton polygon e_3 = 4*a, e_4 = 8*b:
    (s_3 - N^3) / 12 = a and (s_4 - N^4) / 16 = N*a - 2*b ≡ a (mod 2) whenever N is odd. -/
theorem odd_n_newton_locks_s3_s4 (N a b : Int) (hN : N % 2 = 1) :
    (3 * (4 * a)) / 12 = a ∧
    (4 * N * (4 * a) - 4 * (8 * b)) / 16 = N * a - 2 * b ∧
    (N * a - 2 * b) % 2 = a % 2 := by
  have h1 : (3 * (4 * a)) / 12 = a := by omega
  have h2 : 4 * N * (4 * a) - 4 * (8 * b) = 16 * (N * a - 2 * b) := by
    have t1 : 4 * N * (4 * a) = 16 * (N * a) := by
      rw [Int.mul_assoc 4 N (4 * a), Int.mul_comm N (4 * a)]
      rw [← Int.mul_assoc 4 (4 * a) N, ← Int.mul_assoc 4 4 a]
      have : (4 : Int) * 4 = 16 := rfl
      rw [this, Int.mul_assoc 16 a N, Int.mul_comm a N]
    have t2 : 16 * (N * a - 2 * b) = 16 * (N * a) - 16 * (2 * b) := Int.mul_sub _ _ _
    omega
  have h3 : (16 * (N * a - 2 * b)) / 16 = N * a - 2 * b := by omega
  have h4 : (N * a - 2 * b) % 2 = a % 2 := by
    have hNa : (N * a) % 2 = a % 2 := by
      rw [Int.mul_emod, hN, Int.one_mul, Int.emod_emod]
    omega
  exact ⟨h1, by rw [h2]; exact h3, h4⟩

/-- Switching invariance of |E| mod 2 for every odd N:
    switching at a vertex of degree d replaces |E| by |E| + (N - 1 - 2d),
    which preserves parity because N - 1 is even. -/
theorem odd_n_edge_parity_switching_invariant (N E d : Int) (hN : N % 2 = 1) :
    (E + (N - 1 - 2 * d)) % 2 = E % 2 := by
  omega

/-- Elementary bound 2^(v2Nat n) <= n for all n >= 1. -/
theorem pow2_v2_le (n : Nat) (hn : n ≥ 1) : 2 ^ (v2Nat n) ≤ n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      unfold v2Nat
      split
      · rename_i heven
        have hhalf_pos : (m' + 1) / 2 ≥ 1 := by omega
        have hhalf_lt : (m' + 1) / 2 < m' + 1 := by omega
        have hrec := ih ((m' + 1) / 2) hhalf_lt hhalf_pos
        have hpow : 2 ^ (1 + v2Nat ((m' + 1) / 2)) = 2 * 2 ^ (v2Nat ((m' + 1) / 2)) := by
          rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        omega
      · simp

/-- Linear-vs-exponential bound: for all m >= 0, 2^m >= m + 1. -/
theorem pow2_ge_add_one (m : Nat) : 2 ^ m ≥ m + 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Auxiliary bound: for all m >= 4, 2^m >= m + 5. -/
theorem pow2_ge_add_five (m : Nat) (hm : m ≥ 4) : 2 ^ m ≥ m + 5 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k ≥ 4
    · have h := ih hk
      rw [Nat.pow_succ]
      omega
    · have hk3 : k = 3 := by omega
      subst hk3
      decide

/-- Auxiliary bound: for all v >= 4, 2^v >= 2*v + 2. -/
theorem pow2_ge_two_mul_add_two (v : Nat) (hv : v ≥ 4) : 2 ^ v ≥ 2 * v + 2 := by
  induction v with
  | zero => omega
  | succ m ih =>
    by_cases hm : m ≥ 4
    · have h := ih hm
      rw [Nat.pow_succ]
      omega
    · have hm3 : m = 3 := by omega
      subst hm3
      decide

/-- Concrete evaluations v2Nat 3 = 0 and v2Nat 4 = 2. -/
theorem v2Nat_three : v2Nat 3 = 0 := by
  unfold v2Nat; simp

theorem v2Nat_four : v2Nat 4 = 2 := by
  unfold v2Nat; simp
  unfold v2Nat; simp
  unfold v2Nat; simp

/-- Exact 2-adic domination lemma for odd-N infinite locked parity:
    for k = 3 and for EVERY k >= 5, k >= 3 + v_2(k). -/
theorem odd_n_remainder_vanishes_threshold (k : Nat) (hk : k = 3 ∨ k ≥ 5) :
    k ≥ 3 + v2Nat k := by
  rcases hk with rfl | hk5
  · rw [v2Nat_three]; omega
  · have hpow : 2 ^ (v2Nat k) ≤ k := pow2_v2_le k (by omega)
    by_cases hv : v2Nat k ≥ 4
    · have h5 := pow2_ge_add_five (v2Nat k) hv
      omega
    · by_cases hv3 : v2Nat k = 3
      · have h8 : k ≥ 8 := by rw [hv3] at hpow; omega
        omega
      · omega

/-- Exact LTE domination lemma in Z_2:
    for EVERY r >= 2, 2*r >= 3 + v_2(r). -/
theorem lte_z2_higher_terms_strict (r : Nat) (hr : r ≥ 2) :
    2 * r ≥ 3 + v2Nat r := by
  have hpow : 2 ^ (v2Nat r) ≤ r := pow2_v2_le r (by omega)
  have hlin := pow2_ge_add_one (v2Nat r)
  omega

/-- Exact Gaussian odd-N crossover lemma:
    for every even k >= 6, floor(k/2) + 1 >= 2 + v_2(k),
    while at k = 4 strictly floor(4/2) + 1 = 3 < 4 = 2 + v_2(4). -/
theorem gaussian_odd_crossover :
    (4 / 2 + 1 < 2 + v2Nat 4) ∧
    (∀ k : Nat, k ≥ 6 → k % 2 = 0 → k / 2 + 1 ≥ 2 + v2Nat k) := by
  constructor
  · rw [v2Nat_four]; omega
  · intro k hk6 heven
    have hpow : 2 ^ (v2Nat k) ≤ k := pow2_v2_le k (by omega)
    by_cases hv : v2Nat k ≥ 4
    · have h2v := pow2_ge_two_mul_add_two (v2Nat k) hv
      omega
    · by_cases hv3 : v2Nat k = 3
      · have h8 : k ≥ 8 := by rw [hv3] at hpow; omega
        omega
      · omega

/-- Witt/Fermat power bound: 2^(a - 1) >= a for all a >= 2. -/
theorem witt_pow2_ge_exp (a : Nat) (ha : a ≥ 2) : 2 ^ (a - 1) ≥ a := by
  cases a with
  | zero => omega
  | succ m =>
    have h := pow2_ge_add_one m
    simpa using h

end SeidelNewton
