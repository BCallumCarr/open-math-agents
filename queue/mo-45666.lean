import OMAStatements.S_mo_45666

-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_45666

theorem OMA.solution : type_of% @OMA.S_mo_45666.main := by
  have h0 : (0 : ℂ) ∈ closure D := Metric.mem_closure_iff.2 fun ε hε =>
    ⟨ε / 2, by simp [D, hε], by simp [abs_of_pos hε, hε]⟩
  have hne (z) (hz : z ∈ D) : z ≠ 0 := ne_of_apply_ne Complex.re hz.ne'
  refine ⟨isOpen_lt continuous_const Complex.continuous_re,
    convex_halfSpace_gt Complex.reLm.isLinear 0, h0, Inv.inv,
    differentiableOn_inv.mono hne, fun z hz => ?_, fun z _ => inv_inv z, fun ⟨g, hg, he⟩ => ?_⟩
  · exact show 0 < z⁻¹.re from Complex.inv_re z ▸ div_pos hz (Complex.normSq_pos.2 (hne z hz))
  · simpa using Set.EqOn.of_subset_closure (fun z hz => (congrArg (z * ·) (he hz)).trans (mul_inv_cancel₀ (hne z hz)))
      (continuousOn_id.mul hg) continuousOn_const subset_closure subset_rfl h0
