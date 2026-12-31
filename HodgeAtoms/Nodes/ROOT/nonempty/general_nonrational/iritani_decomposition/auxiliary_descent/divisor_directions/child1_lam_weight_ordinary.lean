module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.borel_component_restriction
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.character_lambda_sub
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child2

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum TensorProduct BigOperators Classical

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

variable
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)

/-- On the ordinary lattice (last coordinate zero), the character weight of
`λ - [D̂]` equals the third coordinate `v.2 1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1.lam_weight.ordinary"]
theorem divisorDirections_child1_lam_weight_ordinary :
    let W := W[X.over,I]
    letI : ModObj (Grp.X Ttor) W := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    let Wbl : Over Base := Bl[X.over ⊗ Pline, DeformationCenter[X.over,I]]
    let actBl : ModObj (Grp.X Ttor) Wbl :=
      letI := gKir.action
      letI : IsMonHom (Iso.refl (Grp.X Ttor)).hom := show IsMonHom (𝟙 (Grp.X Ttor)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X Ttor)) (masterBlowupIso X.over I)
    letI : ModObj (Grp.X Ttor) Wbl := actBl
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Wbl) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Wbl) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Wbl) := complexPoint_continuousSMul Wbl
    let core := topologicalLineBundleOnPoints Wbl
      (gKir.deformationCartier.toInvertibleSheaf.dual).obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
        (gKir.deformationCartier.toInvertibleSheaf.dual).obj)
    let classDBl : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Wbl) 2 :=
      equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
        hKir.analyticDivisor.lift hKir.analyticDivisor.lift_one hKir.analyticDivisor.lift_mul
        hKir.analyticDivisor.lift_continuous
    let heqIso : ∀ (t : ℂˣ) (w : ComplexPoint W),
        Point.continuousMap (masterBlowupIso X.over I).hom (t • w) =
          t • Point.continuousMap (masterBlowupIso X.over I).hom w := by
      intro t w
      change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ gKir.action.smul) ≫
          (masterBlowupIso X.over I).hom =
        lift (ClosedPointAction.pointsEquiv.symm t) (w ≫ (masterBlowupIso X.over I).hom) ≫
          ((𝟙 (Grp.X Ttor) ⊗ₘ (masterBlowupIso X.over I).inv) ≫ gKir.action.smul ≫ (masterBlowupIso X.over I).hom)
      rw [Category.assoc, ← Category.assoc (lift _ (w ≫ _))]
      congr 1
      rw [lift_map, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let classD : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2 :=
      ConcreteCategory.hom
        (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap (masterBlowupIso X.over I).hom) heqIso 2)
        classDBl
    let lam : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2 :=
      (borelLambda (ComplexPoint W) ℂ) 2
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
      (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
    let weight (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2) :
        (NX × (Fin 3 → ℤ)) →+ ℂ :=
      (masterNumericalCharacter W ξ
        (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)).comp
        ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp unpack)
    ∀ v, v.2 2 = 0 → weight (lam - classD) v = ((v.2 1 : ℤ) : ℂ) := by
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  refine fun v hv => ?_
  refine (masterNumericalCharacter_lambda_sub X.over I r hr hcodim gKir
    (masterFixedInclusion_equivariant gKir (coprod.inl ≫ coprod.inl)
      (iF := gKir.infinityComponent) (by simp))
    (masterFixedInclusion_equivariant gKir coprod.inr (iF := gKir.centerComponent) (by simp))
    (masterFixedInclusion_equivariant gKir (coprod.inr ≫ coprod.inl) (iF := gKir.special) (by simp))
    _ (masterExceptionalDivisorClass X.over I gKir) ?_ ?_ ?_ v).trans ?_
  · exact borelRestriction_eq_of_comp
      (divisorRestrictionClassD_infinity_eq_zero X.over I gKir hKir) <|
        ContinuousMap.ext fun x => (AlgebraicGeometry.Point.map_comp_apply _ _ x).symm
  · exact borelRestriction_eq_of_comp
      (divisorRestrictionClassD_special_center X.over I r hr gKir hKir 0).2.2 <|
        ContinuousMap.ext fun x => (AlgebraicGeometry.Point.map_comp_apply _ _ x).symm
  · exact borelRestriction_eq_of_comp
      (divisorRestrictionClassD_special_center X.over I r hr gKir hKir 0).2.1 <|
        ContinuousMap.ext fun x => (AlgebraicGeometry.Point.map_comp_apply _ _ x).symm
  · rw [hv, Int.cast_zero, add_zero]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions
