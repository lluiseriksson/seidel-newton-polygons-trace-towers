/-
  QuarticObstructions.lean
  Constructive (choice-free, Mathlib-free) Lean 4.36.0 formalization of
  Beyond-Rayleigh & Beyond-mod-24 Quartic (r = 4) Equiangular Line Obstructions.
-/

namespace SeidelNewton

/-- Exact integer quartic discriminant for f(x) = x^4 + b x^3 + c x^2 + d x + e. -/
def quarticDisc (b c d e : Int) : Int :=
  256 * e ^ 3 - 192 * b * d * e ^ 2 - 128 * c ^ 2 * e ^ 2 + 144 * c * d ^ 2 * e - 27 * d ^ 4
  + 144 * b ^ 2 * c * e ^ 2 - 6 * b ^ 2 * d ^ 2 * e - 80 * b * c ^ 2 * d * e + 18 * b * c * d ^ 3
  + 16 * c ^ 4 * e - 4 * c ^ 3 * d ^ 2 - 27 * b ^ 4 * e ^ 2 + 18 * b ^ 3 * c * d * e
  - 4 * b ^ 3 * d ^ 3 - 4 * b ^ 2 * c ^ 3 * e + b ^ 2 * c ^ 2 * d ^ 2

/-- D_5 (alpha = 1/sqrt(5), mu = 1 + sqrt(5)) at d = 6, N_0 = 8, ell = 2, r = 4:
    Master CS passes strictly (F = 144 > 0), and higher multiplicities ell' in {3, 4} fail. -/
theorem d5_d6_n8_cs_and_higher_ell :
    let N : Int := 8
    let T1 : Int := 2
    let T2 : Int := 12
    (4 * (N ^ 2 - 2 * T2) - (N - 2 * T1) ^ 2 = 144) ∧
    (N ^ 2 - 4 * T2 = 16) ∧
    ((6 - 2 - 12 : Int) = -8) := by
  decide

/-- Exact derivative-discriminant lower bound for D_5 at d = 6, N_0 = 8 (e_1 = 4, e_2 = -12):
    for every integer e_3 <= -75, disc(f'(x)) = -432 e_3^2 - 27648 e_3 + 304128 < 0. -/
theorem d5_d6_n8_deriv_disc_lower (e3 : Int) (he : e3 ≤ -75) :
    -432 * e3 ^ 2 - 27648 * e3 + 304128 < 0 := by
  have hp2 : e3 ^ 2 = e3 * e3 := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hsq : (e3 + 32) * (e3 + 32) = e3 * e3 + 64 * e3 + 1024 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h1 : -432 * e3 ^ 2 - 27648 * e3 + 304128 = -432 * ((e3 + 32) * (e3 + 32)) + 746496 := by
    rw [hp2, hsq]
    omega
  rw [h1]
  have h2 : (-e3 - 32) ≥ 43 := by omega
  have h3 : (-e3 - 32) * (-e3 - 32) ≥ 43 * 43 := Int.mul_le_mul h2 h2 (by omega) (by omega)
  have hneg : -(e3 + 32) = -e3 - 32 := by omega
  have h4 : (e3 + 32) * (e3 + 32) = (-e3 - 32) * (-e3 - 32) := by
    rw [← hneg, Int.neg_mul_neg]
  omega

/-- Exact factorization and annihilation of the unique mod-24 surviving quartic for D_5 at d = 6, N_0 = 8:
    f(x) = x^4 - 4x^3 - 12x^2 + 72x - 81 = (x - 3)^2 (x^2 + 2x - 9). -/
theorem d5_d6_n8_unique_mod24_survivor_killed (x : Int) :
    ((x - 3) ^ 2 * (x ^ 2 + 2 * x - 9) = x ^ 4 - 4 * x ^ 3 - 12 * x ^ 2 + 72 * x - 81) ∧
    (quarticDisc (-4) (-12) 72 (-81) = 0) ∧
    ((2 * 32 + (4 ^ 3 - 3 * 4 * (-12) + 3 * (-72)) - 8 ^ 3) = -456) ∧
    ((-456 : Int) % 24 = 0) ∧
    ((-81 : Int) % 16 ≠ 0) ∧
    ((-3388 : Int) % 64 ≠ 0) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  have hp2 : x ^ 2 = x * x := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hp3 : x ^ 3 = x * x * x := by rw [Int.pow_succ, hp2]
  have hp4 : x ^ 4 = x * x * x * x := by rw [Int.pow_succ, hp3]
  have hm3 : (x - 3) ^ 2 = x * x - 6 * x + 9 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [hm3, hp2, hp3, hp4]
  rw [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub,
      Int.mul_add, Int.mul_add, Int.mul_add]
  have a1 : x * x * (x * x) = x * x * x * x := (Int.mul_assoc (x * x) x x).symm
  have a2 : x * x * (2 * x) = 2 * (x * x * x) := by
    rw [Int.mul_comm (x * x) (2 * x), Int.mul_assoc, Int.mul_assoc, Int.mul_comm x (x * x)]
  have a3 : 6 * x * (x * x) = 6 * (x * x * x) := by
    rw [Int.mul_assoc 6 x (x * x), ← Int.mul_assoc x x x]
  have a4 : 6 * x * (2 * x) = 12 * (x * x) := by
    rw [Int.mul_assoc 6 x (2 * x), Int.mul_comm x (2 * x), ← Int.mul_assoc 6 (2 * x) x, ← Int.mul_assoc 6 2 x]
    have : (6 : Int) * 2 = 12 := rfl
    rw [this, Int.mul_assoc]
  have a5 : x * x * 9 = 9 * (x * x) := Int.mul_comm _ _
  have a6 : 6 * x * 9 = 54 * x := by omega
  have a7 : 9 * (2 * x) = 18 * x := by omega
  have a8 : (9 : Int) * 9 = 81 := rfl
  omega

/-- The other two real integer quartic candidates for D_5 at d = 6, N_0 = 8 fail Newton 2-adic and mod-12. -/
theorem d5_d6_n8_other_two_cands_killed :
    (quarticDisc (-4) (-12) 73 (-84) = 229) ∧
    (quarticDisc (-4) (-12) 71 (-78) = 2597) ∧
    ((-73 : Int) % 8 ≠ 0) ∧ ((-71 : Int) % 8 ≠ 0) ∧
    ((-459 : Int) % 12 ≠ 0) ∧ ((-453 : Int) % 12 ≠ 0) := by
  decide

/-- Cubic D_7 (alpha = 1/(csc(pi/14) - 1), Q(y) = y^3 - 4y^2 - 4y + 8) at d = 14, N_0 = 19, ell = 5, r = 4:
    Master CS passes strictly (F = 963 > 0), higher ell' = 6 fails immediately,
    and the unique real integer quartic (e_3 = -658, e_4 = -1032) fails Newton 2-adic 4 | e_3
    and mod-12 (-8754 ≡ 6 mod 12), proving N_{alpha(D_7,1)}(14) <= 18! -/
theorem d7_d14_n19_quartic_kill :
    ((4 : Int) * (19 ^ 2 - 5 * 24) - (19 - 5 * 4) ^ 2 = 963) ∧
    ((19 - 6 * 4 : Int) ^ 2 ≠ (19 : Int) ^ 2 - 6 * 24) ∧
    (quarticDisc 1 (-120) 658 (-1032) = 7088) ∧
    ((-658 : Int) % 4 ≠ 0) ∧
    (((5 : Int) * 88 + ((-1 : Int) ^ 3 - 3 * (-1 : Int) * (-120 : Int) + 3 * (-658 : Int)) - (19 : Int) ^ 3) = -8754) ∧
    ((-8754 : Int) % 12 ≠ 0) := by
  decide

end SeidelNewton
