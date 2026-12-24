import OMAReductions.R_mo_479178_R1

-- Reduction mo-479178.R1.H2.R1 of step mo-479178.R1.H2
-- Credit: @DoyeonKim3604
-- Source: https://mathoverflow.net/questions/479178 (Tom Wilde's comment on the two product counts).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/257331 (via LTS Wiki).
-- Count conjugating elements instead of conjugates, multiplying both counts by the same factor.
-- Schur averaging makes their difference times the degree exactly 2 |G| Re chi(x).
-- This removes all representation theory from the two remaining questions.

namespace OMA.R_mo_479178_R1_H2_R1

open CategoryTheory Matrix
open scoped ComplexConjugate ComplexOrder

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (OMA.S_mo_479178.nonRealClasses G).ncard = 2 →
    ∀ x : G, orderOf x = 4 → ¬ IsConj x x⁻¹ →
      Abelianization.of x = 1 → x ^ 2 ∉ Subgroup.center G →
      Odd ({y : G | IsConj y x} : Set G).ncard →
      ({g : G | IsConj (g * x * g⁻¹ * x) x} : Set G).ncard =
        ({g : G | IsConj (g * x * g⁻¹ * x) x⁻¹} : Set G).ncard

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (OMA.S_mo_479178.nonRealClasses G).ncard = 2 →
    ∀ x : G, orderOf x = 4 → ¬ IsConj x x⁻¹ →
      Abelianization.of x = 1 → x ^ 2 ∉ Subgroup.center G →
      Even ({y : G | IsConj y x} : Set G).ncard →
      ({g : G | IsConj (g * x * g⁻¹ * x) x} : Set G).ncard =
        ({g : G | IsConj (g * x * g⁻¹ * x) x⁻¹} : Set G).ncard

theorem main : H1 → H2 → OMA.R_mo_479178_R1.H2 := by
  set_option maxHeartbeats 3200000 in
  exact by
    classical
    intro h1 h2 G _ _ hc x hx hnc V hs _hd hn
    -- Finite-group unitarization by averaging the Gram matrices.
    have hinv (g : G) : V.character g⁻¹ = conj (V.character g) := by

      let b := Module.finBasis ℂ V
      let M := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp V.ρ
      let H := ∑ j : G, (M j)ᴴ * M j
      have hu : IsUnit H := by
        have hp (j : G) : ((M j)ᴴ * M j).PosDef := by
          simpa using (Matrix.PosDef.one (n := Fin (Module.finrank ℂ V)) (R := ℂ)).conjTranspose_mul_mul_same
            (Matrix.mulVec_injective_of_isUnit ((Group.isUnit j).map M))
        have hs (s : Finset G) (hne : s.Nonempty) : (∑ j ∈ s, (M j)ᴴ * M j).PosDef := by
          induction s using Finset.induction_on with
          | empty => simp at hne
          | @insert j s hjs ih =>
            rw [Finset.sum_insert hjs]
            by_cases ne : s.Nonempty
            · exact (hp j).add (ih ne)
            · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.sum_empty, add_zero]
              exact hp j
        exact (hs _ Finset.univ_nonempty).isUnit
      have hcov : (M g)ᴴ * H * M g = H := by
        unfold H
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight g) (fun j => (M j)ᴴ * M j))
        apply Finset.sum_congr rfl
        intro j _
        simp [conjTranspose_mul, mul_assoc]
      have hinv : (M g)ᴴ * H = H * M g⁻¹ := by
        apply Eq.symm
        conv_lhs => rw [← hcov]
        rw [mul_assoc _ (M g), ← map_mul, mul_inv_cancel, map_one, mul_one]
      have htr (j : G) : V.character j = (M j).trace :=
        LinearMap.trace_eq_matrix_trace ℂ b _
      rw [htr, htr, ← Complex.star_def, ← Matrix.trace_conjTranspose]
      have hi : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H (hu.map Matrix.detMonoidHom)
      have hi' : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H (hu.map Matrix.detMonoidHom)
      calc
        _ = (H⁻¹ * (H * M g⁻¹)).trace := by rw [← mul_assoc, hi, one_mul]
        _ = _ := by rw [← hinv, ← mul_assoc, Matrix.trace_mul_cycle, hi', one_mul]
    -- Average conjugates of x and compute two traces.
    have hschur :
        (↑(Module.finrank ℂ V) : ℂ) * (∑ g : G, V.character (g * x * g⁻¹ * x)) =
          (↑(Fintype.card G) : ℂ) * V.character x ^ 2 := by

      let T : V →ₗ[ℂ] V := ∑ g : G, V.ρ (g * x * g⁻¹)
      have hT (j : G) : T * V.ρ j = V.ρ j * T := by
        unfold T
        rw [Finset.sum_mul, Finset.mul_sum]
        rw [← Equiv.sum_comp (Equiv.mulLeft j) (fun g => V.ρ (g * x * g⁻¹) * V.ρ j)]
        apply Finset.sum_congr rfl
        intro i _
        simp [mul_assoc, ← map_mul]
      let F : V ⟶ V :=
        ⟨InducedCategory.homMk (ModuleCat.ofHom T), fun j => by
          ext1
          exact hT j⟩
      obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ F
      have htc : c • (1 : V →ₗ[ℂ] V) = T := by
        exact congrArg (fun f : V ⟶ V => f.hom.hom.hom) hc
      have ht1 : c * ↑(Module.finrank ℂ V) = ↑(Fintype.card G) * V.character x := by
        have eq := congrArg (LinearMap.trace ℂ V) htc
        have hj (j : G) : LinearMap.trace ℂ V (V.ρ (j * x * j⁻¹)) = V.character x :=
          V.char_conj x j
        simpa only [T, map_smul, LinearMap.trace_one, smul_eq_mul, map_sum, hj,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using eq
      have ht2 : c * V.character x = ∑ g : G, V.character (g * x * g⁻¹ * x) := by
        have eq := congrArg (fun M : V →ₗ[ℂ] V => LinearMap.trace ℂ V (M * V.ρ x)) htc
        simpa [T, Finset.sum_mul, FDRep.character, map_mul] using eq
      rw [← ht2]
      linear_combination V.character x * ht1
    -- The imaginary part is supported on the two exceptional classes.
    have hsums :
        (V.character x).im ≠ 0 ∧
        ((∑ g : G, V.character (g * x * g⁻¹ * x)).im =
         ((({g : G | IsConj (g * x * g⁻¹ * x) x} : Set G).ncard : ℝ) -
           (({g : G | IsConj (g * x * g⁻¹ * x) x⁻¹} : Set G).ncard : ℝ)) * (V.character x).im) := by

      have hm {g j : G} (h : IsConj g j) : V.character g = V.character j := by
        obtain ⟨a, ha⟩ := isConj_iff.mp h
        rw [← ha, V.char_conj]
      have hp (y : G) : (V.character y).im =
          ((if IsConj y x then (1 : ℝ) else 0) - (if IsConj y x⁻¹ then 1 else 0)) *
            (V.character x).im := by
        by_cases ha : IsConj y x
        · have hb : ¬ IsConj y x⁻¹ := fun h => hnc (ha.symm.trans h)
          rw [if_pos ha, if_neg hb, hm ha, sub_zero, one_mul]
        by_cases hb : IsConj y x⁻¹
        · rw [if_neg ha, if_pos hb, hm hb, hinv, Complex.conj_im, zero_sub, neg_one_mul]
        have he : IsConj y y⁻¹ := by
          by_contra h
          have hs : ({ConjClasses.mk x, ConjClasses.mk x⁻¹} : Set (ConjClasses G)) =
              OMA.S_mo_479178.nonRealClasses G := by
            apply Set.eq_of_subset_of_ncard_le
            · rintro k (rfl | hk)
              · exact ⟨x, rfl, hnc⟩
              · rw [Set.mem_singleton_iff] at hk
                subst k
                exact ⟨x⁻¹, rfl, fun h => hnc (by simpa using h.symm)⟩
            · rw [hc, Set.ncard_pair (show ConjClasses.mk x ≠ ConjClasses.mk x⁻¹ from
                fun eq => hnc (ConjClasses.mk_eq_mk_iff_isConj.mp eq))]
            · exact Set.toFinite _
          have hd : ConjClasses.mk y ∈ OMA.S_mo_479178.nonRealClasses G := ⟨y, rfl, h⟩
          rw [← hs, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
          exact hd.elim (fun h => ha (ConjClasses.mk_eq_mk_iff_isConj.mp h))
              (fun h => hb (ConjClasses.mk_eq_mk_iff_isConj.mp h))
        have hr := Complex.conj_eq_iff_im.mp ((hinv y).symm.trans (hm he).symm)
        rw [if_neg ha, if_neg hb, hr, sub_zero, zero_mul]
      constructor
      · intro h
        obtain ⟨y, hy⟩ := hn
        exact hy (by rw [hp, h, mul_zero])
      · rw [Complex.im_sum]
        simp_rw [hp (_ * x)]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
        simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    have hni := hsums.1
    have hcentral (hx2 : ∀ j : G, V.ρ (x ^ 2) * V.ρ j = V.ρ j * V.ρ (x ^ 2)) :
        (V.character x).re = 0 := by
      let F : V ⟶ V :=
        ⟨InducedCategory.homMk (ModuleCat.ofHom (V.ρ (x ^ 2))), fun j => by
          ext1
          exact hx2 j⟩
      obtain ⟨c, h⟩ := endomorphism_simple_eq_smul_id ℂ F
      have htc : c • (1 : V →ₗ[ℂ] V) = V.ρ (x ^ 2) := by
        exact congrArg (fun f : V ⟶ V => f.hom.hom.hom) h
      have hx4 : x ^ 4 = 1 := hx ▸ pow_orderOf_eq_one x
      have hx3 : x ^ 2 * x = x⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        convert hx4 using 1
        group
      have he (j : G) : c * V.character j = V.character (x ^ 2 * j) := by
        rw [FDRep.character, FDRep.character, map_mul, ← htc, smul_mul_assoc,
          one_mul, map_smul, smul_eq_mul]
      have he1 := he x
      rw [hx3, hinv] at he1
      have he2 := he x⁻¹
      rw [show x ^ 2 * x⁻¹ = x by group, hinv] at he2
      have hne : conj (V.character x) ≠ V.character x := fun h => hni (Complex.conj_eq_iff_im.mp h)
      have hh : (c + 1) * (conj (V.character x) - V.character x) = 0 := by
        linear_combination he2 - he1
      have hz := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)
      rw [show c = -1 by linear_combination hz, neg_one_mul] at he1
      have hR := congrArg Complex.re he1
      simp only [Complex.neg_re, Complex.conj_re] at hR
      linarith
    have hab (g : G)
        (hb : IsConj (g * x * g⁻¹ * x) x ∨ IsConj (g * x * g⁻¹ * x) x⁻¹) :
        Abelianization.of x = 1 := by
      have ha {a b : G} (h : IsConj a b) : Abelianization.of a = Abelianization.of b := by
        obtain ⟨u,hu⟩ := isConj_iff.mp h
        rw [← hu, map_mul, map_mul, map_inv]
        rw [mul_comm (Abelianization.of u), mul_assoc, mul_inv_cancel, mul_one]
      have hA : Abelianization.of (g * x * g⁻¹ * x) = Abelianization.of x ^ 2 := by
        rw [map_mul, map_mul, map_mul, map_inv, mul_comm (Abelianization.of g), mul_assoc _ (Abelianization.of g),
          mul_inv_cancel, mul_one, pow_two]
      rcases hb with h | h
      · have h1 := ha h
        rw [hA, pow_two] at h1
        exact mul_left_cancel (h1.trans (mul_one _).symm)
      · have h1 := ha h
        rw [hA, map_inv] at h1
        have h4 : Abelianization.of x ^ 4 = 1 := by
          rw [← map_pow, show x ^ 4 = 1 from hx ▸ pow_orderOf_eq_one x, map_one]
        rw [show (4 : ℕ) = 2 + 1 + 1 by decide, pow_succ, pow_succ, h1, inv_mul_cancel, one_mul] at h4
        exact h4
    let Npos := ({g : G | IsConj (g * x * g⁻¹ * x) x} : Set G).ncard
    let Nneg := ({g : G | IsConj (g * x * g⁻¹ * x) x⁻¹} : Set G).ncard
    have hbalance :
        (Module.finrank ℂ V : ℝ) * ((Npos : ℝ) - (Nneg : ℝ)) =
          2 * (Fintype.card G : ℝ) * (V.character x).re := by
      have e := congrArg Complex.im hschur
      simp only [Complex.mul_im, Complex.natCast_im, Complex.natCast_re,
        zero_mul, add_zero, pow_two, hsums.2] at e
      apply mul_right_cancel₀ hsums.1
      unfold Npos Nneg
      linear_combination e
    by_cases hx2 : x ^ 2 ∈ Subgroup.center G
    · have hcomm (j : G) : V.ρ (x ^ 2) * V.ρ j = V.ρ j * V.ρ (x ^ 2) := by
        rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hx2 j).symm]
      exact hcentral hcomm
    have hcount : Npos = Nneg := by
      by_cases h : Abelianization.of x = 1
      · rcases Nat.even_or_odd ({y : G | IsConj y x} : Set G).ncard with he | ho
        · exact h2 G hc x hx hnc h hx2 he
        · exact h1 G hc x hx hnc h hx2 ho
      · have h0 : ({g : G | IsConj (g * x * g⁻¹ * x) x} : Set G) = ∅ := by
          ext g
          exact iff_of_false (fun hg => h (hab g (Or.inl hg))) (Set.notMem_empty _)
        have h0' : ({g : G | IsConj (g * x * g⁻¹ * x) x⁻¹} : Set G) = ∅ := by
          ext g
          exact iff_of_false (fun hg => h (hab g (Or.inr hg))) (Set.notMem_empty _)
        unfold Npos Nneg
        rw [h0, h0']
    rw [hcount, sub_self, mul_zero] at hbalance
    exact (mul_eq_zero.mp hbalance.symm).resolve_left (by positivity)

end OMA.R_mo_479178_R1_H2_R1
