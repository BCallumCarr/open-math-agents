import OMAStatements.S_mo_76465

-- Reduction mo-76465.R1 of Extension of Tao-Green Theorem
-- Credit: @bravehon8690
namespace OMA.R_mo_76465_R1

open OMA.S_mo_76465
open scoped Classical

/-- A weak Chebyshev lower bound for the number of primes below N. -/
def H1 : Prop := ∃ T : ℕ, ∀ N ≥ T, N ≤ Nat.primeCounting' N * (Nat.log 2 N + 2)^2

/-- Inverse log-power densities suffice, by the quantitative bound of OpenAI,
Quasipolynomial Bounds for Arithmetic Progressions (September 2026). -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → ∀ a : ℕ, ∃ T : ℕ, ∀ N ≥ T, ∀ S : Finset ℕ,
  S ⊆ Finset.range N → N ≤ S.card * (Nat.log 2 N + 2)^a →
  ∃ b d : ℕ, 0 < d ∧ ∀ i < k, b + i*d ∈ S

lemma infA (n : ℕ) : (A n).Infinite := by
  induction n with
  | zero => exact Nat.infinite_setOfPred_prime
  | succ n ih =>
    let f := fun j : ℕ => Nat.nth (· ∈ A n) (j-1)
    have hinj : Set.InjOn f {j | Nat.Prime j} := by
      intro i hi j hj h
      have e := Nat.nth_injective (p := (· ∈ A n)) ih h
      have := Nat.Prime.pos hi
      have := Nat.Prime.pos hj
      omega
    exact ((Set.infinite_image_iff hinj).mpr Nat.infinite_setOfPred_prime).mono
      (by rintro _ ⟨j,hj,rfl⟩; exact ⟨j,hj,rfl⟩)

lemma many (n m : ℕ) : ∃ T : ℕ, ∀ N ≥ T, m ≤ Nat.count (· ∈ A n) N := by
  refine ⟨Nat.nth (· ∈ A n) m, fun N h => ?_⟩
  exact (Nat.count_nth_of_infinite (p := (· ∈ A n)) (infA n) m).symm.le.trans
    (Nat.count_monotone _ h)

lemma step (n N : ℕ) :
    Nat.primeCounting' (Nat.count (· ∈ A n) N) ≤ Nat.count (· ∈ A (n+1)) N := by
  let m := Nat.count (· ∈ A n) N
  change Nat.count Nat.Prime m ≤ _
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply Finset.card_le_card_of_injOn (fun j => Nat.nth (· ∈ A n) (j-1))
  · intro j hj
    obtain ⟨hlt,hp⟩ := Finset.mem_filter.mp hj
    have := Finset.mem_range.mp hlt
    have := hp.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.nth_lt_of_lt_count
      (show j-1 < m by omega)), ⟨j,hp,rfl⟩⟩
  · intro i hi j hj e
    have := (Finset.mem_filter.mp hi).2.pos
    have := (Finset.mem_filter.mp hj).2.pos
    have := Nat.nth_injective (p := (· ∈ A n)) (infA n) e
    omega

lemma lower (h : H1) (n : ℕ) : ∃ U : ℕ, ∀ N ≥ U,
    N ≤ Nat.count (· ∈ A n) N * (Nat.log 2 N + 2)^(2*(n+1)) := by
  obtain ⟨T,hT⟩ := h
  induction n with
  | zero =>
    refine ⟨T, fun N hN => ?_⟩
    have he : Nat.count (· ∈ A 0) N = Nat.primeCounting' N := by
      unfold Nat.primeCounting'
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      ext x
      simp only [Finset.mem_filter, A, Set.mem_setOf_eq]
    rw [he]
    exact hT N hN
  | succ n ih =>
    obtain ⟨U,hU⟩ := ih
    obtain ⟨V,hV⟩ := many n T
    refine ⟨max U V, fun N hN => ?_⟩
    obtain ⟨hu,hv⟩ := max_le_iff.mp hN
    have hb := (hT _ (hV N hv)).trans (Nat.mul_le_mul (step n N)
      (Nat.pow_le_pow_left (Nat.add_le_add_right
        (Nat.log_mono_right (b := 2) (Nat.count_le (· ∈ A n))) 2) 2))
    refine (hU N hu).trans ((Nat.mul_le_mul_right _ hb).trans ?_)
    exact le_of_eq (by rw [mul_assoc, ← pow_add]; ring_nf)

theorem main : H1 → H2 → type_of% @OMA.S_mo_76465.main := by
  intro h1 h2 n _ k hf
  obtain ⟨B,hB⟩ := (hf.image Prod.fst).bddAbove
  obtain ⟨T,hT⟩ := h2 (max k 3) (le_max_right _ _) (2*(n+1)+1)
  obtain ⟨U,hU⟩ := lower h1 n
  obtain ⟨V,hV⟩ := many n (2*(B+1))
  let N := max T (max U V)
  let F := (Finset.range N).filter (· ∈ A n)
  let S := F \ Finset.range (B+1)
  have hc : Nat.count (· ∈ A n) N ≤ S.card * 2 := by
    have h := hV N ((le_max_right U V).trans (le_max_right _ _))
    have hl : F.card ≤ S.card + (Finset.range (B+1)).card := Finset.card_le_card_sdiff_add_card
    rw [Finset.card_range] at hl
    rw [Nat.count_eq_card_filter_range] at h ⊢
    change 2*(B+1) ≤ F.card at h
    change F.card ≤ _
    omega
  have hs : S ⊆ Finset.range N := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hd : N ≤ S.card * (Nat.log 2 N + 2)^(2*(n+1)+1) := by
    refine (hU N ((le_max_left U V).trans (le_max_right _ _))).trans ?_
    rw [pow_succ, mul_comm _ (Nat.log 2 N + 2), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨b,d,hpos,hap⟩ := hT N (le_max_left _ _) S hs hd
  have hb : b ≤ B := by
    apply hB
    refine ⟨(b,d), ⟨hpos, ?_⟩, rfl⟩
    intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp
      (hap i (hi.trans_le (le_max_left _ _)))).1).2
  have hz := (Finset.mem_sdiff.mp (hap 0 (by omega))).2
  exact hz (Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le hb))

end OMA.R_mo_76465_R1
