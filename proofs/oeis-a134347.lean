import OMAStatements.S_oeis_a134347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a134347.main := by
  intro n k hkn
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  simp only [OMA.S_oeis_a134347.T, OMA.S_oeis_a134347.A134346]
  rw [show k + d + 1 = k + (d + 1) by ring, Finset.sum_range_add]
  have z : ∑ x ∈ Finset.range k, (-1 : ℤ) ^ (k + d - x) * ((k + d).choose x : ℤ) *
      ((2 ^ (x + 1) - 1) * (x.choose k : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    rw [Nat.choose_eq_zero_of_lt hx]
    simp
  rw [z, zero_add]
  have step : ∀ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ (k + d - (k + i)) * ((k + d).choose (k + i) : ℤ) *
      ((2 ^ (k + i + 1) - 1) * ((k + i).choose k : ℤ)) =
      ((k + d).choose k : ℤ) * (2 ^ (k + 1) * (2 ^ i * (-1) ^ (d - i) * (d.choose i : ℤ)) -
        (1 ^ i * (-1) ^ (d - i) * (d.choose i : ℤ))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hc : (k + d).choose (k + i) * (k + i).choose k = (k + d).choose k * d.choose i := by
      rw [Nat.choose_mul (show k ≤ k + i by omega)]
      congr 2 <;> omega
    have hc' : ((k + d).choose (k + i) : ℤ) * ((k + i).choose k : ℤ) =
        ((k + d).choose k : ℤ) * (d.choose i : ℤ) := by exact_mod_cast hc
    rw [show k + d - (k + i) = d - i by omega]
    linear_combination ((-1 : ℤ) ^ (d - i) * (2 ^ (k + i + 1) - 1)) * hc'
  rw [Finset.sum_congr rfl step, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← add_pow, ← add_pow]
  norm_num
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [if_pos (by omega), zero_pow (by omega)]
    ring
