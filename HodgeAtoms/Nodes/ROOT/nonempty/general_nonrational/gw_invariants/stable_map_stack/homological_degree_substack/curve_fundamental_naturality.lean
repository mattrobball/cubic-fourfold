module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The integral fundamental class of a smooth connected projective curve is natural under
isomorphism over `ℂ`. -/
@[blueprint "curve_fundamental_naturality"]
theorem curveFundamental_naturality
    (X Y : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension 1 X.hom] [IsProjective X.hom] [ConnectedSpace X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left]
    (e : X ⟶ Y) [IsIso e] (he : e.left ≫ Y.hom = X.hom) :
    HodgeAtoms.IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map e)
      ((HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint X)) 2).symm
        (Classical.choose (integral_complex_fundamental_class 1 X))) =
    (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y)) 2).symm
        (Classical.choose (integral_complex_fundamental_class 1 Y)) := by
  have hdom : AlgebraicGeometry.IsDominant e.left := inferInstance
  have hsurj : Function.Surjective (AlgebraicGeometry.Point.continuousMap e) := by
    haveI : IsIso (complexAnalytification.map e) := inferInstance
    intro y
    use (inv (complexAnalytification.map e) y)
    exact IsIso.inv_hom_id_apply (complexAnalytification.map e) y
  have hdeg1 : HodgeAtoms.finiteFunctionFieldExtensionAlongMorphism ℂ e.left = some 1 := by
    haveI : IsIso e.left := inferInstance
    letI : Algebra Y.left.functionField X.left.functionField :=
      (e.left.functionFieldAlgHom ℂ).toAlgebra
    have hE : (e.left.functionFieldAlgHom ℂ).comp
        ((inv e).left.functionFieldAlgHom ℂ) = AlgHom.id ℂ _ := by
      have hleft : e.left ≫ (inv e).left = 𝟙 X.left := by
        have h := IsIso.hom_inv_id e
        have hleft := congrArg Over.Hom.left h
        simpa using hleft
      rw [← AlgebraicGeometry.Scheme.Hom.functionFieldAlgHom_comp]
      simp [hleft]
    have hE' : ((inv e).left.functionFieldAlgHom ℂ).comp
        (e.left.functionFieldAlgHom ℂ) = AlgHom.id ℂ _ := by
      have hleft : (inv e).left ≫ e.left = 𝟙 Y.left := by
        have h := IsIso.inv_hom_id e
        have hleft := congrArg Over.Hom.left h
        simpa using hleft
      rw [← AlgebraicGeometry.Scheme.Hom.functionFieldAlgHom_comp]
      simp [hleft]
    let L : Y.left.functionField ≃ₗ[Y.left.functionField] X.left.functionField :=
      { toFun := e.left.functionFieldAlgHom ℂ
        invFun := (inv e).left.functionFieldAlgHom ℂ
        map_add' := (e.left.functionFieldAlgHom ℂ).map_add
        map_smul' := fun b b' ↦ (e.left.functionFieldAlgHom ℂ).map_mul b b'
        left_inv := fun b ↦ AlgHom.congr_fun hE' b
        right_inv := fun a ↦ AlgHom.congr_fun hE a }
    have hFinite : Module.Finite Y.left.functionField X.left.functionField := by
      have hSelf : Module.Finite Y.left.functionField Y.left.functionField := ⟨{1}, by simp⟩
      haveI : FiniteDimensional Y.left.functionField Y.left.functionField := hSelf
      exact L.finiteDimensional
    have hFinrank : Module.finrank Y.left.functionField X.left.functionField = 1 := by
      rw [← L.finrank_eq, Module.finrank_self]
    unfold HodgeAtoms.finiteFunctionFieldExtensionAlongMorphism
    simp
    exact ⟨hFinite, hFinrank⟩
  obtain ⟨_, edeg, hdeg, hint, _⟩ := generic_degree_fundamental_class 1 X Y e hsurj
  have hedeg : edeg = 1 := by
    rw [hdeg] at hdeg1
    exact Option.some.inj hdeg1
  subst hedeg
  simp at hint
  have hXeq : Classical.choose (integral_complex_fundamental_class 1 X) =
      Classical.choose
        (ExistsUnique.exists (analytic_manifold_orientation_fundamental_class 1 X).2.2.2) :=
    (integral_complex_fundamental_class 1 X).unique
      (Classical.choose_spec (integral_complex_fundamental_class 1 X)).1
      (Classical.choose_spec
        (ExistsUnique.exists (analytic_manifold_orientation_fundamental_class 1 X).2.2.2))
  have hYeq : Classical.choose (integral_complex_fundamental_class 1 Y) =
      Classical.choose
        (ExistsUnique.exists (analytic_manifold_orientation_fundamental_class 1 Y).2.2.2) :=
    (integral_complex_fundamental_class 1 Y).unique
      (Classical.choose_spec (integral_complex_fundamental_class 1 Y)).1
      (Classical.choose_spec
        (ExistsUnique.exists (analytic_manifold_orientation_fundamental_class 1 Y).2.2.2))
  rw [hXeq, hYeq]
  refine EquivLike.injective
    (HodgeAtoms.IntegralKronecker.homologyComparison (complexAnalytification.obj Y) 2) ?_
  refine (HodgeAtoms.IntegralKronecker.homologyComparison_naturality 2
    (complexAnalytification.map e) _).trans ?_
  have e1 : (HodgeAtoms.IntegralKronecker.homologyComparison (complexAnalytification.obj X) 2)
        ((HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint X)) 2).symm
          (Classical.choose
            (ExistsUnique.exists (analytic_manifold_orientation_fundamental_class 1 X).2.2.2))) =
      Classical.choose
        (ExistsUnique.exists (analytic_manifold_orientation_fundamental_class 1 X).2.2.2) :=
    AddEquiv.apply_symm_apply _ _
  have e2 : (HodgeAtoms.IntegralKronecker.homologyComparison (complexAnalytification.obj Y) 2)
        ((HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y)) 2).symm
          (Classical.choose
            (ExistsUnique.exists (analytic_manifold_orientation_fundamental_class 1 Y).2.2.2))) =
      Classical.choose
        (ExistsUnique.exists (analytic_manifold_orientation_fundamental_class 1 Y).2.2.2) :=
    AddEquiv.apply_symm_apply _ _
  exact (congrArg
    (fun w => AlgebraicTopology.Singular.homologyMap ℤ 2 (complexAnalytification.map e) w) e1).trans
    (hint.trans e2.symm)

end HodgeAtoms
