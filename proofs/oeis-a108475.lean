import OMAStatements.S_oeis_a108475
import Mathlib

open OMA.S_oeis_a108475 PowerSeries

noncomputable def OMA.c (n : ℕ) : ℚ := ((pell (n + 1) * pellLucas n : ℤ) : ℚ)

lemma OMA.crec (n : ℕ) : OMA.c (n + 3) = 5 * OMA.c (n + 2) + 5 * OMA.c (n + 1) - OMA.c n := by
  simp only [OMA.c]
  have p2 : pell (n + 2) = 2 * pell (n + 1) + pell n := rfl
  have p3 : pell (n + 3) = 2 * pell (n + 2) + pell (n + 1) := rfl
  have p4 : pell (n + 4) = 2 * pell (n + 3) + pell (n + 2) := rfl
  have l2 : pellLucas (n + 2) = 2 * pellLucas (n + 1) + pellLucas n := rfl
  have l3 : pellLucas (n + 3) = 2 * pellLucas (n + 2) + pellLucas (n + 1) := rfl
  rw [show n + 3 + 1 = n + 4 by ring, show n + 2 + 1 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring,
    p4, l3, p3, l2, p2]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a108475.main := by
  have hD : constantCoeff (1 - 5 * X - 5 * X ^ 2 + X ^ 3 : PowerSeries ℚ) ≠ 0 := by simp
  have key : mk OMA.c * (1 - 5 * X - 5 * X ^ 2 + X ^ 3 : PowerSeries ℚ) = 1 - 3 * X := by
    have e : (1 - 5 * X - 5 * X ^ 2 + X ^ 3 : PowerSeries ℚ) =
        1 - C 5 * X ^ 1 - C 5 * X ^ 2 + X ^ 3 := by simp only [map_ofNat, pow_one]
    have r : (1 - 3 * X : PowerSeries ℚ) = C 1 * X ^ 0 - C 3 * X ^ 1 := by
      simp only [pow_zero, pow_one, map_one, mul_one, map_ofNat]
    rw [e, r]
    ext n
    simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mk]
    rw [mul_comm (mk _) (C 5 * X ^ 1), mul_comm (mk _) (C 5 * X ^ 2), mul_comm (mk _) (X ^ 3),
      mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul',
      coeff_X_pow_mul']
    simp only [coeff_C_mul, coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> norm_num [OMA.c, pell, pellLucas]
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      simp only [if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
        show k + 3 - 3 = k by omega, OMA.crec]
      ring
  have hm : mk OMA.c = (1 - 3 * X : PowerSeries ℚ) * (1 - 5 * X - 5 * X ^ 2 + X ^ 3)⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hD, key]
  intro n
  simp only [a]
  rw [← hm, coeff_mk, OMA.c]
  push_cast
  rfl
