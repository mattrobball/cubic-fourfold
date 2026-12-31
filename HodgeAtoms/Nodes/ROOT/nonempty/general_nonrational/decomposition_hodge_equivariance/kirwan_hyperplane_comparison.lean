module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.comparison_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The hyperplane used by the Kirwan map is the comparison image of the rational
exceptional class used in the blowup decomposition. -/
theorem degenerationHyperplane_eq_rationalToComplexComparison
    {X : Over (Spec (CommRingCat.of ℂ))} {I : X.left.IdealSheafData}
    {g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩}
    (h : DegenerationHyperplaneClasses g)
    (d : ℕ) [hs : SmoothOfRelativeDimension d (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.hom)]
    (hd : h.ordinaryDivisorDimension = d) :
    let Y := Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.hom)
    letI : SmoothOfRelativeDimension d Y.hom := hs
    letI : T2Space (ComplexPoint Y) := h.ordinaryDivisorHausdorff
    letI : SecondCountableTopology (ComplexPoint Y) := h.ordinaryDivisorSecondCountable
    let D := TopCat.of (ComplexPoint Y)
    h.p = rationalToComplexComparison D 2 (integralToRationalCohomology D 2
      (algebraicLineBundleFirstChernClass Y d
        (cartierDivisorRestrictedBundle I.exceptionalDivisor
          (blowupExceptionalDivisor_isEffectiveCartier I)))) := by
  subst d
  let Y := Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.hom)
  let : SmoothOfRelativeDimension h.ordinaryDivisorDimension Y.hom := hs
  let : T2Space (ComplexPoint Y) := h.ordinaryDivisorHausdorff
  let : SecondCountableTopology (ComplexPoint Y) := h.ordinaryDivisorSecondCountable
  let L := g.ordinaryCartier.toInvertibleSheaf
  have e := algebraicLineBundleFirstChernClass_eq_of_iso Y h.ordinaryDivisorDimension
    (InvertibleSheaf.pullbackDualIso I.exceptionalDivisor.subschemeι L)
  dsimp only
  rw [rationalToComplexComparison_apply,
    rationalToComplexCohomology_cochainModelComparison_integralToRational,
    cartierDivisorRestrictedBundle_def, algebraicLineBundleFirstChernClass_dual,
    e, algebraicLineBundleFirstChernClass_dual, neg_neg]
  exact h.p_firstChern

end HodgeAtoms
