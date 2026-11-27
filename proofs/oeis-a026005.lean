import OMAStatements.S_oeis_a026005
import Mathlib

lemma OMA.cc (n : ℕ) : ((4 * n + 1).choose n : ℚ) =
    (4 * n + 1).factorial / (n.factorial * (3 * n + 1).factorial) := by
  rw [Nat.cast_choose ℚ (by omega : n ≤ 4 * n + 1), show 4 * n + 1 - n = 3 * n + 1 by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a026005.main := by
  intro k
  simp only [OMA.S_oeis_a026005.a, OMA.cc]
  rw [show 4 * (k + 2) + 1 = 4 * k + 8 + 1 by ring, show 3 * (k + 2) + 1 = 3 * k + 6 + 1 by ring,
    show 4 * (k + 1) + 1 = 4 * k + 4 + 1 by ring, show 3 * (k + 1) + 1 = 3 * k + 3 + 1 by ring]
  simp only [Nat.factorial_succ, show 4 * k + 8 = 4 * k + 7 + 1 by ring,
    show 4 * k + 7 = 4 * k + 6 + 1 by ring, show 4 * k + 6 = 4 * k + 5 + 1 by ring,
    show 4 * k + 5 = 4 * k + 4 + 1 by ring, show 4 * k + 4 = 4 * k + 3 + 1 by ring,
    show 4 * k + 3 = 4 * k + 2 + 1 by ring, show 4 * k + 2 = 4 * k + 1 + 1 by ring,
    show 3 * k + 6 = 3 * k + 5 + 1 by ring, show 3 * k + 5 = 3 * k + 4 + 1 by ring,
    show 3 * k + 4 = 3 * k + 3 + 1 by ring, show 3 * k + 3 = 3 * k + 2 + 1 by ring,
    show 3 * k + 2 = 3 * k + 1 + 1 by ring, Nat.factorial_succ]
  have : ((4 * k + 1).factorial : ℚ) ≠ 0 := by positivity
  have : ((3 * k + 1).factorial : ℚ) ≠ 0 := by positivity
  have : (k.factorial : ℚ) ≠ 0 := by positivity
  have : (3 * (k : ℚ) + 2) ≠ 0 := by positivity
  have : (3 * ((k : ℚ) + 1) + 2) ≠ 0 := by positivity
  have : (3 * ((k : ℚ) + 2) + 2) ≠ 0 := by positivity
  push_cast
  field_simp
  ring
