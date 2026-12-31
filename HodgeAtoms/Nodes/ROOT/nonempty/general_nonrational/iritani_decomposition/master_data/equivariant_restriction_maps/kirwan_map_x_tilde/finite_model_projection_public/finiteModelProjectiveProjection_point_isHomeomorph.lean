module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection

public section

universe u

namespace HodgeAtoms

/-- For a point, the finite Borel projective projection is a homeomorphism:
the nonzero-vector quotient by `ℂˣ` and the unit-sphere quotient by the circle
define the same projective space. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.projective_projection_point_homeomorph"]
theorem finiteModelProjectiveProjection_point_isHomeomorph (n : ℕ) :
    IsHomeomorph (finiteModelProjectiveProjection PUnit.{u + 1} n) := by
  -- The forward map on quotient classes, as in its definition.
  let v (p : ↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × PUnit.{u + 1}) :
      EuclideanSpace ℂ (Fin (n + 1)) :=
    WithLp.toLp 2 p.1.val
  have hv : Continuous v :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℂ)).comp
      (continuous_subtypeVal.comp continuous_fst)
  have hv₀ (p : ↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × PUnit.{u + 1}) :
      v p ≠ 0 :=
    fun h => p.1.property (congrArg WithLp.ofLp h)
  have hf_apply : ∀ p : ↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × PUnit.{u + 1},
      finiteModelProjectiveProjection PUnit.{u + 1} n
          (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2) =
        TauCeti.ComplexProjectiveSpace.mk n (TauCeti.normalizeToSphere v hv hv₀ p) :=
    fun p => rfl
  -- A unit vector, read as a nonzero vector paired with the point, gives a class
  -- in the finite Borel model of a point.
  have hvec_ne : ∀ w : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
      WithLp.ofLp w.val ≠ 0 := by
    intro w
    have hnorm : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    have hw : w.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    exact fun h => hw (by simpa using congrArg (WithLp.toLp 2) h)
  let sphereMap : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
      ↥(borelApproximation PUnit.{u + 1} n) := fun w =>
    TauCeti.BalancedProduct.mk ℂˣ ⟨WithLp.ofLp w.val, hvec_ne w⟩ PUnit.unit
  have hsphere_cont : Continuous sphereMap := by
    apply continuous_quotient_mk'.comp
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) => ℂ)).comp continuous_subtypeVal
    · exact continuous_const
  have hinv : ∀ (c : Metric.sphere (0 : ℂ) 1)
      (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1),
      sphereMap (c • x) = sphereMap x := by
    intro c x
    have hc : (c : ℂ) ≠ 0 := by
      have hnorm : ‖(c : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp c.property
      exact norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    refine TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
      ⟨Units.mk0 (c : ℂ) hc, ?_, Subsingleton.elim _ _⟩
    apply Subtype.ext
    ext i
    simp [Units.smul_def, smul_eq_mul]
  -- The inverse: a point of projective space is represented by a unit vector,
  -- which gives a class in the Borel quotient.
  let g : TauCeti.ComplexProjectiveSpace n → ↥(borelApproximation PUnit.{u + 1} n) :=
    TauCeti.ComplexProjectiveSpace.lift n sphereMap hinv
  have hg_apply : ∀ w : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
      g (TauCeti.ComplexProjectiveSpace.mk n w) = sphereMap w :=
    fun w => TauCeti.ComplexProjectiveSpace.lift_mk n sphereMap hinv w
  have hg_cont : Continuous g := by
    apply (TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk n).continuous_comp_iff.mp
    have hcomp : g ∘ TauCeti.ComplexProjectiveSpace.mk n = sphereMap :=
      funext hg_apply
    rw [hcomp]
    exact hsphere_cont
  refine isHomeomorph_iff_exists_inverse.mpr
    ⟨(finiteModelProjectiveProjection PUnit.{u + 1} n).continuous, g, ?_, ?_, hg_cont⟩
  · -- Left inverse: normalize a nonzero vector, then read it back.
    intro z
    induction z using TauCeti.BalancedProduct.ind with
    | h e a =>
      refine (congrArg g (hf_apply (e, a))).trans ?_
      rw [hg_apply]
      have he : e.val ≠ 0 := e.property
      have hnorm : ‖WithLp.toLp 2 e.val‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (fun h => he (congrArg WithLp.ofLp h))
      have htne : ((‖WithLp.toLp 2 e.val‖⁻¹ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast inv_ne_zero hnorm
      refine TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
        ⟨Units.mk0 _ htne, ?_, Subsingleton.elim _ _⟩
      apply Subtype.ext
      ext i
      simp [v, TauCeti.coe_normalizeToSphere_apply, NormedSpace.normalize, Units.smul_def,
        smul_eq_mul]
  · -- Right inverse: a unit vector is its own normalization.
    intro z
    induction z using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h w =>
      rw [hg_apply]
      have h1 := hf_apply (⟨WithLp.ofLp w.val, hvec_ne w⟩, PUnit.unit)
      refine h1.trans ?_
      congr 1
      apply Subtype.ext
      have hnorm : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
      simp only [TauCeti.coe_normalizeToSphere_apply]
      show NormedSpace.normalize w.val = w.val
      exact NormedSpace.normalize_eq_self_of_norm_eq_one hnorm

end HodgeAtoms
