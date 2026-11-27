import OMAStatements.S_oeis_a203232
import Mathlib

open OMA.S_oeis_a203232 PowerSeries

lemma OMA.two (n : ℕ) : products (n + 2) =
    (6 * (products n).1, 6 * (products n).2 + 5 * (products n).1) := by
  have h1 : digit n * digit (n + 1) = 6 := by
    simp only [digit]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
      rw [h] <;> rw [show (n + 1) % 2 = 1 - n % 2 by omega, h] <;> norm_num
  have h2 : digit n + digit (n + 1) = 5 := by
    simp only [digit]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
      rw [h] <;> rw [show (n + 1) % 2 = 1 - n % 2 by omega, h] <;> norm_num
  show ((products n).1 * digit n * digit (n + 1),
      ((products n).2 * digit n + (products n).1) * digit (n + 1) + (products n).1 * digit n) = _
  ext
  · simp only; linear_combination (products n).1 * h1
  · simp only; linear_combination (products n).2 * h1 + (products n).1 * h2

lemma OMA.rec (m : ℕ) : a (m + 4) = 12 * a (m + 2) - 36 * a m := by
  simp only [a]
  rw [OMA.two (m + 2), OMA.two m]
  simp only
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a203232.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega]
    exact OMA.rec m
  · have e : (1 - C 6 * X ^ 2 : PowerSeries ℤ) ^ 2 = 1 - C 12 * X ^ 2 + C 36 * X ^ 4 := by
      simp only [map_ofNat]; ring
    have r : (X ^ 1 + C 5 * X ^ 2 + C 4 * X ^ 3 : PowerSeries ℤ) =
        C 1 * X ^ 1 + C 5 * X ^ 2 + C 4 * X ^ 3 := by simp
    rw [e, r]
    ext n
    simp only [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_mk]
    rw [mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul',
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_X_pow]
    simp only [coeff_mk]
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n <;> decide
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 4 = k by omega, OMA.rec]
      ring
