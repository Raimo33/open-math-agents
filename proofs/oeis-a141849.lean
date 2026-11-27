import OMAStatements.S_oeis_a141849
import Mathlib

namespace OMA.P_a141849

open OMA.S_oeis_a141849 Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

lemma eval_q (a : ZMod p) : (shiftedQuotient p).eval a = ∑ j ∈ range 11, (a + 1) ^ j := by
  simp [shiftedQuotient, eval_finset_sum]

lemma eval_q_mul (a : ZMod p) : (shiftedQuotient p).eval a * a = (a + 1) ^ 11 - 1 := by
  rw [eval_q, ← geom_sum_mul]; ring

lemma eval_q_zero : (shiftedQuotient p).eval 0 = 11 := by
  rw [eval_q]; simp

lemma eleven_ne (hp : p ≠ 11) : (11 : ZMod p) ≠ 0 := by
  intro h
  have : ((11 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have h11 : Nat.Prime 11 := by norm_num
  rcases (Nat.dvd_prime h11).mp this with h1 | h1
  · exact (Fact.out : p.Prime).one_lt.ne' h1
  · exact hp h1

lemma mem_iff (hp : p ≠ 11) (a : ZMod p) :
    (shiftedQuotient p).eval a = 0 ↔ a ≠ 0 ∧ (a + 1) ^ 11 = 1 := by
  constructor
  · intro h
    have ha : a ≠ 0 := by
      rintro rfl; rw [eval_q_zero] at h; exact eleven_ne hp h
    refine ⟨ha, ?_⟩
    have := eval_q_mul a
    rw [h, zero_mul] at this
    exact (sub_eq_zero.mp this.symm)
  · rintro ⟨ha, h⟩
    have := eval_q_mul a
    rw [h, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right ha

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    p % 11 = 1 ↔
      (Finset.univ.filter (fun a : ZMod p => (shiftedQuotient p).eval a = 0)).card = 10 := by
  intro p _
  have hpp : p.Prime := Fact.out
  by_cases hp : p = 11
  · subst hp
    have hR : (Finset.univ.filter (fun a : ZMod 11 => (shiftedQuotient 11).eval a = 0)) ⊆ {0} := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      by_contra h0
      rw [mem_singleton] at h0
      have := eval_q_mul a
      rw [ha, zero_mul, ZMod.pow_card, add_sub_cancel_right] at this
      exact h0 this.symm
    have := card_le_card hR
    simp only [card_singleton] at this
    constructor
    · intro h; norm_num at h
    · intro h; omega
  · set R := Finset.univ.filter (fun a : ZMod p => (shiftedQuotient p).eval a = 0)
    have hR : R.card = ((nthRootsFinset 11 (1 : ZMod p)).erase 1).card := by
      apply Finset.card_nbij' (fun a => a + 1) (fun y => y - 1)
      · intro a ha
        simp only [R, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_iff hp] at ha
        simp only [coe_erase, Set.mem_sdiff, mem_coe, mem_nthRootsFinset (by norm_num : 0 < 11),
          Set.mem_singleton_iff]
        exact ⟨ha.2, fun h => ha.1 (by simpa using h)⟩
      · intro y hy
        simp only [coe_erase, Set.mem_sdiff, mem_coe, mem_nthRootsFinset (by norm_num : 0 < 11),
          Set.mem_singleton_iff] at hy
        simp only [R, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_iff hp]
        exact ⟨sub_ne_zero.mpr hy.2, by simpa using hy.1⟩
      · intro a _; simp
      · intro y _; simp
    have h1 : (1 : ZMod p) ∈ nthRootsFinset 11 (1 : ZMod p) :=
      (mem_nthRootsFinset (by norm_num) _).mpr (one_pow _)
    rw [hR, card_erase_of_mem h1]
    constructor
    · intro h11
      have h11' : 11 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
      have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 11 h11'
      have hprim : IsPrimitiveRoot (x : ZMod p) 11 := by
        rw [IsPrimitiveRoot.coe_units_iff, ← hx]; exact IsPrimitiveRoot.orderOf x
      rw [hprim.card_nthRootsFinset]
    · intro hc
      by_contra h11
      have hsub : nthRootsFinset 11 (1 : ZMod p) ⊆ {1} := by
        intro y hy
        rw [mem_nthRootsFinset (by norm_num)] at hy
        have hy0 : y ≠ 0 := by rintro rfl; simp at hy
        have h2 := ZMod.pow_card_sub_one_eq_one hy0
        have hg : Nat.gcd 11 (p - 1) = 1 := by
          have h11p : Nat.Prime 11 := by norm_num
          rcases Nat.coprime_or_dvd_of_prime h11p (p - 1) with h | h
          · exact h
          · have := hpp.two_le; omega
        have := pow_gcd_eq_one.mpr ⟨hy, h2⟩
        rw [hg, pow_one] at this
        simp [this]
      have := card_le_card hsub
      simp at this
      omega

end OMA.P_a141849

theorem OMA.solution : type_of% @OMA.S_oeis_a141849.main := OMA.P_a141849.main
