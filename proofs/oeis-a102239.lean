import OMAStatements.S_oeis_a102239

namespace OMA.P_a102239

open OMA.S_oeis_a102239

lemma s_succ (n : ℕ) : s (n + 1) = s n + 5 ^ (n + 1) := by
  simp [s, Finset.sum_range_succ]

lemma s_closed (n : ℕ) : 4 * s n + 1 = 5 ^ (n + 1) := by
  induction n with
  | zero => simp [s]
  | succ n ih => rw [s_succ, pow_succ]; omega

lemma s_mod (n : ℕ) : s n % 2 = (n + 1) % 2 := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    rw [s_succ]
    have : 5 ^ (n + 1) % 2 = 1 := by rw [Nat.pow_mod]; simp
    omega

theorem main :
    ∀ n : ℕ, (a (n + 2) : ℤ) = 4 * (a (n + 1) : ℤ) + 5 * (a n : ℤ) - 2 := by
  intro n
  have h0 := s_closed n
  have h1 : 4 * s (n + 1) + 1 = 5 * 5 ^ (n + 1) := by rw [s_closed]; ring
  have h2 : 4 * s (n + 2) + 1 = 25 * 5 ^ (n + 1) := by rw [s_closed]; ring
  have m0 := s_mod n
  have m1 := s_mod (n + 1)
  have m2 := s_mod (n + 2)
  simp only [a]
  rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
  · have q0 : s n % 2 = 1 := by omega
    have q1 : s (n + 1) % 2 = 0 := by omega
    have q2 : s (n + 2) % 2 = 1 := by omega
    rw [q0, q1, q2, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.sub_zero]
    push_cast; linarith
  · have q0 : s n % 2 = 0 := by omega
    have q1 : s (n + 1) % 2 = 1 := by omega
    have q2 : s (n + 2) % 2 = 0 := by omega
    rw [q0, q1, q2, Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_zero]
    push_cast; linarith

end OMA.P_a102239

theorem OMA.solution : type_of% @OMA.S_oeis_a102239.main := OMA.P_a102239.main
