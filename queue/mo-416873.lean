import OMAStatements.S_mo_416873

open OMA.S_mo_416873

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_416873.main := by
  intro K L _ _ _ _ p _ _ x hx f
  obtain ⟨n, hn⟩ := IsPurelyInseparable.minpoly_eq_X_sub_C_pow K p x
  have hf : f = (X - C x) ^ (p ^ n) := hn
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hx (minpoly.mem_range_of_degree_eq_one _ _ (by
    rw [← degree_map _ (algebraMap K L), hn, h]; simp))
  have hp2 : 2 ≤ p ^ n :=
    le_trans (Nat.Prime.two_le (Fact.out)) (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hn0) p)
  have hev : ∀ {T : Type _} [CommRing T] [Algebra L T] (y : T),
      aeval y f = (y - algebraMap L T x) ^ (p ^ n) := by
    intro T _ _ y
    rw [hf]; simp
  have hroot : ∀ φ : AdjoinRoot f →ₐ[L] L, φ (AdjoinRoot.root f) = x := by
    intro φ
    have h := AdjoinRoot.aeval_algHom_eq_zero f φ
    rw [hev] at h
    simpa [sub_eq_zero] using pow_eq_zero_iff (n := p ^ n) (by omega) |>.mp h
  have mk : ∀ {T : Type _} [CommRing T] [Algebra L T] (y : T), aeval y f = 0 →
      ∃ φ : AdjoinRoot f →ₐ[L] T, φ (AdjoinRoot.root f) = y := by
    intro T _ _ y hy
    refine ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId L T) y ?_, AdjoinRoot.liftAlgHom_root _ _ _ _⟩
    rw [aeval_def] at hy
    simpa [Algebra.toRingHom_ofId] using hy
  refine ⟨⟨n, hn0, hf⟩, ?_, hroot, ?_⟩
  · obtain ⟨φ, hφ⟩ := mk x (by rw [hev, Algebra.algebraMap_self, RingHom.id_apply, sub_self]; exact zero_pow (by omega))
    exact ⟨φ, hφ, fun ψ hψ => AdjoinRoot.algHom_ext (hψ.trans hφ.symm)⟩
  · intro c
    have hz : aeval (TrivSqZeroExt.inl x + TrivSqZeroExt.inr c : TrivSqZeroExt L L) f = 0 := by
      rw [hev, TrivSqZeroExt.algebraMap_eq_inl, add_sub_cancel_left]
      apply pow_eq_zero_of_le hp2
      rw [pow_two, TrivSqZeroExt.inr_mul_inr]
    obtain ⟨φ, hφ⟩ := mk _ hz
    exact ⟨φ, hφ, fun ψ hψ => AdjoinRoot.algHom_ext (hψ.trans hφ.symm)⟩
