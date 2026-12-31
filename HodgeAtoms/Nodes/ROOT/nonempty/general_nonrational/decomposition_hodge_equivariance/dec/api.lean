module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open TauCeti
open scoped DirectSum TensorProduct

namespace HodgeAtoms

section

variable {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [SmoothOfRelativeDimension n fX] [IsProjective fX]
    (I : X.IdealSheafData) [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)

/-- Unfolding equation for `blowupDecompositionExceptional`: it is the Gysin pushforward
along the exceptional divisor, after degree casts, of the cup product with `p^l` composed
with pullback along the projection `π : D → Z`, where `p = c₁(O_D(1))` for the restricted
bundle `cartierDivisorRestrictedBundle`. -/
theorem blowupDecompositionExceptional_eq (l deg : ℕ) (hdeg : 2 * l + 2 ≤ deg) :
    blowupDecompositionExceptional fX n r I hr hrn l deg hdeg =
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    let jOver : YD ⟶ YB :=
      Over.homMk I.exceptionalDivisor.subschemeι (by dsimp [YB, YD])
    let πOver : YD ⟶ YZ := masterExceptionalProj YX I
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let jTop : TD ⟶ TopCat.of (ComplexPoint YB) := TopCat.ofHom (Point.continuousMap jOver)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let hCart : I.exceptionalDivisor.IsEffectiveCartier :=
      blowupExceptionalDivisor_isEffectiveCartier I
    let O1 := cartierDivisorRestrictedBundle I.exceptionalDivisor hCart
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YX.hom := by
      dsimp [YX]
      infer_instance
    letI : IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
    letI : SmoothOfRelativeDimension (n - 1) YD.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
    letI : IsProjective YD.hom :=
      closedSubscheme_isProjective ℂ YB.hom I.exceptionalDivisor.subschemeι
    letI : T2Space (ComplexPoint YD) := IsProjective.complexPoint_t2Space
    letI : CompactSpace (ComplexPoint YD) := IsProjective.complexPoint_compactSpace
    letI : T2Space (ComplexPoint YB) := IsProjective.complexPoint_t2Space
    letI : CompactSpace (ComplexPoint YB) := IsProjective.complexPoint_compactSpace
    letI : SecondCountableTopology (ComplexPoint YD) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin (n - 1) → ℂ) (ComplexPoint YD)
    letI : SecondCountableTopology (ComplexPoint YB) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ) (ComplexPoint YB)
    let orientationD := complexChartTauOrientation (n - 1) (ComplexPoint YD)
    let orientationB := complexChartTauOrientation n (ComplexPoint YB)
    letI : ChartedSpace (Fin (2 * (n - 1)) → ℝ) (ComplexPoint YD) := orientationD.choose
    letI : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint YB) := orientationB.choose
    let oD := orientationD.choose_spec.choose
    let oB := orientationB.choose_spec.choose
    let compD : ∀ j : ℕ,
        TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j ≃ₗ[ℚ]
          Cohomology ℚ TD j :=
      fun j =>
        ((Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℚ) TD))).toLinearEquiv
    let p : Cohomology ℚ TD 2 :=
      (integralToRationalCohomology TD 2) (algebraicLineBundleFirstChernClass YD (n - 1) O1)
    let pPow : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * l) :=
      (singularCohomologyCupPower TD (K := ℚ) ((compD 2).symm p)).1 l
    let cupP : Cohomology ℚ TZ (deg - 2 * l - 2) →ₗ[ℚ]
        Cohomology ℚ TD (2 * l + (deg - 2 * l - 2)) :=
      (compD (2 * l + (deg - 2 * l - 2))).toLinearMap ∘ₗ
        (TD.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom (2 * l) (deg - 2 * l - 2)
          (2 * l + (deg - 2 * l - 2)) rfl
          pPow) ∘ₗ (compD (deg - 2 * l - 2)).symm.toLinearMap ∘ₗ
          cohomologyMap ℚ (deg - 2 * l - 2) πTop
    let hin : 2 * l + (deg - 2 * l - 2) = ((deg - 2 : ℕ) : ℤ).toNat := by omega
    let hm : (0 : ℤ) ≤ ((deg - 2 : ℕ) : ℤ) := by omega
    let ht : (0 : ℤ) ≤ ((deg - 2 : ℕ) : ℤ) -
        (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)) := by omega
    let hout : (((deg - 2 : ℕ) : ℤ) -
        (((2 * (n - 1) : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ))).toNat = deg := by omega
    let castIn := (eqToIso (congrArg (Cohomology ℚ TD) hin)).toLinearEquiv
    let gysin := complexOrientedGysinPushforward ℚ (2 * (n - 1)) (2 * n) (ComplexPoint YD)
      (ComplexPoint YB) oD oB jTop ((deg - 2 : ℕ) : ℤ)
    (eqToIso (congrArg (Cohomology ℚ (TopCat.of (ComplexPoint YB))) hout)).toLinearEquiv.toLinearMap
      ∘ₗ (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left ht)).hom ∘ₗ gysin ∘ₗ
      (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm).symm).hom ∘ₗ castIn.toLinearMap ∘ₗ cupP := by
  rfl

end

end HodgeAtoms
