import OMAStatements.S_oeis_a081670
import Mathlib

lemma OMA.cb (m : ℕ) : ((m + 1).centralBinom : ℚ) = 2 * (2 * m + 1) / (m + 1) * m.centralBinom := by
  have h := Nat.succ_mul_centralBinom_succ m
  have h' : ((m + 1 : ℕ) : ℚ) * ((m + 1).centralBinom : ℚ) = 2 * (2 * m + 1) * m.centralBinom := by
    exact_mod_cast h
  have : ((m : ℚ) + 1) ≠ 0 := by positivity
  push_cast at h'
  field_simp
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a081670.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega]
  simp only [OMA.S_oeis_a081670.a]
  have key : ((m + 3 : ℕ) : ℚ) * (3 * ((m + 3 : ℕ) : ℚ) ^ 2 - 17 * ((m + 3 : ℕ) : ℚ) + 26) *
      ((3 : ℚ) ^ (m + 3) - 1 + ((m + 3).centralBinom : ℚ)) +
      2 * (-12 * ((m + 3 : ℕ) : ℚ) ^ 3 + 71 * ((m + 3 : ℕ) : ℚ) ^ 2 - 131 * ((m + 3 : ℕ) : ℚ) + 60) *
      ((3 : ℚ) ^ (m + 2) - 1 + ((m + 2).centralBinom : ℚ)) +
      (57 * ((m + 3 : ℕ) : ℚ) ^ 3 - 347 * ((m + 3 : ℕ) : ℚ) ^ 2 + 710 * ((m + 3 : ℕ) : ℚ) - 480) *
      ((3 : ℚ) ^ (m + 1) - 1 + ((m + 1).centralBinom : ℚ)) -
      6 * (2 * ((m + 3 : ℕ) : ℚ) - 5) * (3 * ((m + 3 : ℕ) : ℚ) ^ 2 - 11 * ((m + 3 : ℕ) : ℚ) + 12) *
      ((3 : ℚ) ^ m - 1 + (m.centralBinom : ℚ)) = 0 := by
    rw [OMA.cb (m + 2), OMA.cb (m + 1), OMA.cb m]
    have : ((m : ℚ) + 1) ≠ 0 := by positivity
    have : ((m : ℚ) + 1 + 1) ≠ 0 := by positivity
    have : ((m : ℚ) + 1 + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  exact_mod_cast key
