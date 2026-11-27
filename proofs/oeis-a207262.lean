import OMAStatements.S_oeis_a207262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a207262.main := by
  intro t
  simp only
  set m := 4 * t + 2 with hm
  have hm0 : m ≠ 0 := by omega
  rw [← Finset.sum_filter_add_sum_filter_not m.divisors (fun d => 2 ∣ d), add_mul, one_mul,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij' (fun d => d / 2) (fun d => 2 * d) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdm, -⟩, e, rfl⟩ := hd
    refine ⟨⟨?_, hm0⟩, ?_⟩
    · rw [Nat.mul_div_cancel_left e two_pos]; exact Dvd.dvd.trans (Dvd.intro_left 2 rfl) hdm
    · rw [Nat.mul_div_cancel_left e two_pos]
      rintro ⟨f, rfl⟩
      obtain ⟨g, hg⟩ := hdm
      have h4 : 4 ∣ m := ⟨f * g, by rw [hg]; ring⟩
      omega
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdm, -⟩, hodd⟩ := hd
    refine ⟨⟨?_, hm0⟩, dvd_mul_right 2 d⟩
    have h2 : 2 ∣ m := ⟨2 * t + 1, by omega⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd) h2 hdm
  · intro d hd
    simp only [Finset.mem_filter] at hd
    obtain ⟨e, rfl⟩ := hd.2
    simp
  · intro d _
    simp
  · intro d hd
    simp only [Finset.mem_filter] at hd
    obtain ⟨e, rfl⟩ := hd.2
    rw [Nat.mul_div_cancel_left e two_pos, mul_pow]
