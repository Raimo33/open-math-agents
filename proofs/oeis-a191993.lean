import OMAStatements.S_oeis_a191993
import Mathlib

lemma OMA.cb (m : ℕ) : ((m + 1).centralBinom : ℚ) = 2 * (2 * m + 1) / (m + 1) * m.centralBinom := by
  have h := Nat.succ_mul_centralBinom_succ m
  have h' : ((m + 1 : ℕ) : ℚ) * ((m + 1).centralBinom : ℚ) = 2 * (2 * m + 1) * m.centralBinom := by
    exact_mod_cast h
  have : ((m : ℚ) + 1) ≠ 0 := by positivity
  push_cast at h'
  field_simp
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a191993.main := by
  intro t
  simp only [OMA.S_oeis_a191993.a]
  rw [show t + 3 - 1 = t + 1 + 1 by omega, show t + 2 - 1 = t + 1 by omega,
    show t + 1 - 1 = t by omega, show t + 3 = t + 2 + 1 by ring, OMA.cb (t + 2), OMA.cb (t + 1)]
  have : ((t : ℚ) + 1) ≠ 0 := by positivity
  have : ((t : ℚ) + 1 + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring
