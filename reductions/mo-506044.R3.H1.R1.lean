import OMAReductions.R_mo_506044_R3
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Single supported scores at the boundary of McKay's pair-weight problem

Source: https://mathoverflow.net/questions/506044
Credit: @qixingyiguan

For k = 2 or v - k < 2 choose a k-set A. The number of pairs in W
that lie in A is constant for W ≠ A. One common weight on all pairs
outside A cancels this contribution. The resulting moment ratio is one.
On interior slices separate domination by two classes from attainment
within that family.
-/

namespace OMA.R_mo_506044_R3_H1_R1

open OMA.S_mo_506044

/-- Pointwise comparison. The two classes may depend on the arbitrary weighting. -/
def H1 : Prop :=
  ∀ v k : ℕ, 3 ≤ k → 2 * k ≤ v → ∀ w : Finset (Fin v) → ℝ, 0 < moment k 2 w →
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      moment k 4 w / moment k 2 w ^ 2 ≤
        moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b) ^ 2

/-- Attainment for the two-parameter families alone. -/
def H2 : Prop :=
  ∀ v k : ℕ, 3 ≤ k → 2 * k ≤ v →
    ∃ (B : Finset (Fin v)) (c d : ℝ), 0 < moment k 2 (twoClass B c d) ∧
      ∀ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) →
        moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b) ^ 2 ≤
          moment k 4 (twoClass B c d) / moment k 2 (twoClass B c d) ^ 2

variable {v k : ℕ}

theorem fourth_bound (k : ℕ) (w : Finset (Fin v) → ℝ) :
    moment k 4 w ≤ moment k 2 w ^ 2 := by
  unfold moment
  simp only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _

theorem score (A W : Finset (Fin v)) (t : ℝ) :
    (∑ e ∈ W.powersetCard 2, twoClass A t t e) =
      (W.card.choose 2 : ℝ) * t + ((W ∩ A).card.choose 2 : ℝ) * (1 - t) := by
  have pairs : (W.powersetCard 2).filter (fun e => e ⊆ A) = (W ∩ A).powersetCard 2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  calc
    _ = ∑ e ∈ W.powersetCard 2, (t + (if e ⊆ A then (1 : ℝ) else 0) * (1 - t)) := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : e ⊆ A <;> simp [twoClass, h]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, pairs,
        Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_powersetCard]

theorem boundary (hk : 2 ≤ k) (hv : k ≤ v) (edge : k = 2 ∨ v - k < 2) :
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible v k)
        (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b) ^ 2) := by
  obtain ⟨A, hA⟩ := Finset.powersetCard_nonempty.mpr
    (show k ≤ (Finset.univ : Finset (Fin v)).card by simpa using hv)
  have ha := (Finset.mem_powersetCard.mp hA).2
  let m := k - 1
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  let t : ℝ := -(m.choose 2 : ℝ) / m
  have choose : (k.choose 2 : ℝ) = (m : ℝ) + m.choose 2 := by
    have e : k = m + 1 := by dsimp [m]; omega
    rw [e, Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.cast_add]
  have off (W : Finset (Fin v)) (hw : W.card = k) (hne : W ≠ A) :
      (W ∩ A).card.choose 2 = m.choose 2 := by
    have lt : (W ∩ A).card < k := by
      by_contra! ge
      have eq : W ∩ A = W := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hw.le.trans ge)
      have eq' : W ∩ A = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (ha.le.trans ge)
      exact hne (eq.symm.trans eq')
    rcases edge with h | h
    · rw [Nat.choose_eq_zero_of_lt (lt.trans_eq h), Nat.choose_eq_zero_of_lt (show m < 2 by
        dsimp [m]; omega)]
    · have hu : (W ∪ A).card ≤ v := by simpa using Finset.card_le_univ (W ∪ A)
      have hi := Finset.card_union_add_card_inter W A
      rw [show (W ∩ A).card = m by dsimp [m]; omega]
  have moments (p : ℕ) (hp : p ≠ 0) : moment k p (twoClass A t t) = (k.choose 2 : ℝ) ^ p := by
    unfold moment
    rw [Finset.sum_eq_single_of_mem A hA]
    · rw [score, Finset.inter_self, ha]
      congr 1
      ring
    · intro W hW hne
      have hw := (Finset.mem_powersetCard.mp hW).2
      rw [score, hw, off W hw hne, choose]
      have cancel : ((m : ℝ) + m.choose 2) * t + (m.choose 2 : ℝ) * (1 - t) = 0 := by
        dsimp [t]
        field_simp
        ring
      rw [cancel, zero_pow hp]
  have hc : 0 < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have pos : 0 < moment k 2 (twoClass A t t) := (moments 2 (by decide)).symm ▸ sq_pos_of_pos hc
  refine ⟨A, t, t, pos, ?_, ?_⟩
  · intro w
    rw [moments 4 (by decide), moments 2 (by decide), ← pow_mul, show 2 * 2 = 4 by rfl,
      div_self (pow_ne_zero _ hc.ne'), one_mul]
    exact fourth_bound k w
  · intro c h
    exact (div_le_iff₀ (sq_pos_of_pos pos)).2 (h _)

theorem main : H1 → H2 → OMA.R_mo_506044_R3.H1 := by
  intro compare attain v k hk hv side
  by_cases e : k = 2 ∨ v - k < 2
  · exact boundary hk hv e
  have hk' : 3 ≤ k := by omega
  have hv' : 2 * k ≤ v := by omega
  obtain ⟨B,c,d,hb,optimal⟩ := attain v k hk' hv'
  refine ⟨B,c,d,hb,?_,?_⟩
  · intro w
    by_cases pos : 0 < moment k 2 w
    · obtain ⟨A,a,b,ha,h⟩ := compare v k hk' hv' w pos
      exact (div_le_iff₀ (sq_pos_of_pos pos)).mp (h.trans (optimal A a b ha))
    · have zero : moment k 2 w = 0 := le_antisymm (le_of_not_gt pos)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h := fourth_bound k w
      simpa only [zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using h
  · intro x hx
    exact (div_le_iff₀ (sq_pos_of_pos hb)).2 (hx _)

end OMA.R_mo_506044_R3_H1_R1
