import OMAStatements.S_oeis_a127769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a127769.main := by
  intro t
  simp only [OMA.S_oeis_a127769.term]
  rw [show 4 * (t + 1) + 2 = 4 * t + 5 + 1 by ring, show 2 * (t + 1) + 3 = 2 * t + 4 + 1 by ring,
    show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
  simp only [Nat.factorial_succ, show 4 * t + 5 = 4 * t + 4 + 1 by ring,
    show 4 * t + 4 = 4 * t + 3 + 1 by ring, show 4 * t + 3 = 4 * t + 2 + 1 by ring,
    show 2 * t + 4 = 2 * t + 3 + 1 by ring, Nat.factorial_succ]
  have : ((4 * t + 2).factorial : ℚ) ≠ 0 := by positivity
  have : ((2 * t + 3).factorial : ℚ) ≠ 0 := by positivity
  have : ((2 * t).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring
