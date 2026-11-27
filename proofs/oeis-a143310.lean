import OMAStatements.S_oeis_a143310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a143310.main := by
  intro n k hk hkn
  simp only [OMA.S_oeis_a143310.T, OMA.S_oeis_a143310.A000012, OMA.S_oeis_a143310.A127446]
  have hL : ∀ j ∈ Finset.Icc 1 n, ((if j ≤ n then 1 else 0) *
      (if 1 ≤ k ∧ k ≤ j ∧ k ∣ j then j else 0)) = if k ∣ j then j else 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [if_pos hj.2, one_mul]
    by_cases h : k ∣ j
    · rw [if_pos ⟨hk, Nat.le_of_dvd (by omega) h, h⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2.2), if_neg h]
  rw [Finset.sum_congr rfl hL, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun j => j / k) (fun i => i * k) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter] at hj ⊢
    obtain ⟨⟨h1, h2⟩, i, rfl⟩ := hj
    rw [Nat.mul_div_cancel_left i (by omega)]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h <;> [simp at h1; exact h]
    · nlinarith
    · rw [mul_comm]; exact h2
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter] at hi ⊢
    refine ⟨⟨?_, hi.2⟩, dvd_mul_left k i⟩
    nlinarith [hi.1.1]
  · intro j hj
    simp only [Finset.mem_filter, Finset.coe_filter] at hj
    exact Nat.div_mul_cancel hj.2
  · intro i _
    exact Nat.mul_div_cancel i (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.coe_filter] at hj
    exact (Nat.div_mul_cancel hj.2).symm
