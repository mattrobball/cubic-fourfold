module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SupportedInjectiveModel
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic.holomorphic_line_bundle_represents_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic.projective_holomorphic_line_bundle_algebraizes

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance 2000] AlgebraicGeometry.ComplexPoint.complexHasExt

/-- GAGA for the Picard group, in the form used by the Lefschetz `(1,1)` theorem. Every class `ξ`
in `H¹(Y(ℂ), O^*)` on a smooth projective complex variety comes from an algebraic invertible sheaf
`L`: the integral first Chern class of `L`, compared to constant-sheaf cohomology, is the image of
`ξ` under the connecting map of the exponential sequence. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic"]
theorem exists_invertibleSheaf_firstChernClass_eq_connecting
    (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [IsIntegral Y.left] [Smooth Y.hom] [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (hY : «def.projective_variety» Y.left Y.hom)
    (ξ : Sheaf.H (exponentialSequence d (ComplexPoint Y)).X₃ 1) :
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
      SheafSingular.singularToConstantSheafCohomology d (ComplexPoint Y) 2
          (algebraicLineBundleFirstChernClass Y d L) =
        ((Abelian.Ext.mk₀ ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).map
          (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom)).postcomp _ (add_zero 2)
          (Sheaf.H.δ (exponentialSequence_shortExact d (ComplexPoint Y)) 1 2 rfl ξ) :
          CategoryTheory.Sheaf.H (TopCat.Sheaf.const (TopCat.of (ComplexPoint Y)) (AddCommGrpCat.of ℤ)) 2) := by
  obtain ⟨ι, Z, hZ, hξ⟩ := exists_holomorphic_line_bundle_class d (ComplexPoint Y) ξ
  let _ := hZ
  obtain ⟨L, e, he⟩ := exists_algebraic_line_bundle_analytic_iso Y d hY ι Z
  let _ : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y L).1 d
  have hClass : lineBundleClass d (ComplexPoint Y) (generalAnalyticLineBundle Y L).Fiber = ξ :=
    (isomorphism_invariance d (ComplexPoint Y) Z.Fiber (generalAnalyticLineBundle Y L).Fiber
      e he).symm.trans hξ
  refine ⟨L, ?_⟩
  simp only [algebraicLineBundleFirstChernClass, integralFirstChernClass,
    exponentialChernClass, hClass]
  rw [AddEquiv.ofBijective_apply_symm_apply]

end HodgeAtoms
