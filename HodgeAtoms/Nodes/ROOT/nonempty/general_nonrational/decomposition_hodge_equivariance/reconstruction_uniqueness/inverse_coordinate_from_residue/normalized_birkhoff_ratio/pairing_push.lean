module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0

public noncomputable section
open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped TensorProduct
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module (numericalPairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
namespace HodgeAtoms

/-- The numerical character for a pulled-back divisor evaluates on the
pushforward curve, also for non-algebraic complex degree-two classes. -/
theorem numericalPairing_proper_pushforward
    (Y X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian Y.left] [IsLocallyNoetherian X.left]
    [IsProjective Y.hom] [IsProjective X.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (X.left ↘ Spec (.of ℂ))]
    (M N : ℕ) [SmoothOfRelativeDimension M Y.hom] [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (f : Y ⟶ X) [IsProper f.left]
    (ξ : (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (d : oneCycleGroup Y.left ⧸
      (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left, (oneCyclePairing Y.hom L).ker)) :
    (numericalPairing X N).2.choose ξ (properNumericalCurvePushforward f.left (Over.w f) d) =
    (numericalPairing Y M).2.choose (TopCat.singularCohomologyMap (complexAnalytification.map f) 2 ξ) d := by
  refine QuotientAddGroup.induction_on d fun z => ?_
  rw [properNumericalCurvePushforward_mk]
  let a : cyclesOfDimension Y.left 1 := ⟨z.val, mem_cyclesOfDimension_iff.mpr
    (fun x hx => mem_pointsOfDimension.mpr ⟨1, z.property x hx, rfl⟩)⟩
  refine ((numericalPairing X N).2.choose_spec.1 ξ _).trans
    (Eq.trans ?_ ((numericalPairing Y M).2.choose_spec.1 _ z).symm)
  refine Eq.trans ?_ (mixedKroneckerPairing_naturality ℂ (complexAnalytification.map f) 2 ξ _).symm
  have h := projectiveCycleClass_proper_pushforward Y X f 1 ((1 : ℚ) ⊗ₜ[ℤ] cycleClass a)
  rw [TensorProduct.map_tmul, LinearMap.id_apply] at h
  change projectiveCycleClass X 1 ((1 : ℚ) ⊗ₜ[ℤ]
    (HodgeAtoms.Chow.ChowGroup.map ℂ f.left (cycleClass a))) = _ at h
  rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass] at h
  refine congrArg (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X)) 2 ξ) (Eq.trans ?_ h)
  exact congrArg (fun w => projectiveCycleClass X 1 ((1 : ℚ) ⊗ₜ[ℤ] cycleClass w))
    (Subtype.ext (TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap (k := ℂ) f.left a).symm)

end HodgeAtoms
