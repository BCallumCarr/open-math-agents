import OMAStatements.S_oeis_a261491
import Mathlib

open OMA.S_oeis_a261491 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261491.main) := by
  intro h
  obtain ⟨S, _, hcard, hper, _⟩ := h 3 (by norm_num)
  have hs1 : (4 : ℝ) < Real.sqrt 20 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 20 ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hceil : Nat.ceil (2 + Real.sqrt (8 * ((3 : ℕ) : ℝ) - 4)) = 7 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
    constructor <;> linarith
  rw [hceil] at hper
  classical
  unfold perimeter at hper
  set F := (S.product S).filter (fun e : Cell × Cell => Adjacent e.1 e.2) with hF
  let s : Cell → ℤ := fun c => c.1 + c.2
  have hadj : ∀ x y : Cell, Adjacent x y → s x = s y + 1 ∨ s y = s x + 1 := by
    intro x y hxy
    simp only [s]
    rcases hxy with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
  have hsplit : F = F.filter (fun e => s e.1 < s e.2) ∪ F.filter (fun e => s e.2 < s e.1) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      have := hadj e.1 e.2 (Finset.mem_filter.1 he).2
      rcases this with h | h
      · right; exact ⟨he, by omega⟩
      · left; exact ⟨he, by omega⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint (F.filter (fun e => s e.1 < s e.2)) (F.filter (fun e => s e.2 < s e.1)) := by
    rw [Finset.disjoint_filter]
    intro e _ h1 h2
    omega
  have hswap : (F.filter (fun e => s e.2 < s e.1)).card = (F.filter (fun e => s e.1 < s e.2)).card := by
    apply Finset.card_bij (fun e _ => e.swap)
    · intro e he
      simp only [hF, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at he ⊢
      refine ⟨⟨⟨he.1.1.2, he.1.1.1⟩, ?_⟩, he.2⟩
      rcases he.1.2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h1.symm, Or.inr h2⟩
      · exact Or.inl ⟨h1.symm, Or.inl h2⟩
      · exact Or.inr ⟨h1.symm, Or.inr h2⟩
      · exact Or.inr ⟨h1.symm, Or.inl h2⟩
    · intro a _ b _ hab
      exact Prod.swap_injective hab
    · intro b hb
      refine ⟨b.swap, ?_, Prod.swap_swap b⟩
      simp only [hF, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hb ⊢
      refine ⟨⟨⟨hb.1.1.2, hb.1.1.1⟩, ?_⟩, hb.2⟩
      rcases hb.1.2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h1.symm, Or.inr h2⟩
      · exact Or.inl ⟨h1.symm, Or.inl h2⟩
      · exact Or.inr ⟨h1.symm, Or.inr h2⟩
      · exact Or.inr ⟨h1.symm, Or.inl h2⟩
  have heven : F.card = 2 * (F.filter (fun e => s e.1 < s e.2)).card := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [← hsplit] at hu
    omega
  have hle : F.card ≤ 12 := by
    calc F.card ≤ (S.product S).card := Finset.card_filter_le _ _
      _ = 9 := by rw [Finset.product_eq_sprod, Finset.card_product, hcard]
      _ ≤ 12 := by norm_num
  rw [hcard] at hper
  omega
