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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.character_components
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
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
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (ℓX : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.2.1, x ≠ 0 → 0 < ℓX x)
    (ℓXt : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
    (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

/-- A Borel section through a locus along which a degree-two Borel class restricts to zero
has zero Kronecker pairing with that class: naturality of Kronecker evaluation for the
section map, plus functoriality of Borel restriction through the locus inclusion. -/
theorem borelSectionKroneckerEqZeroOfRestrictionEqZero
    {A Y : Type} [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [MulAction ℂˣ PUnit.{1}] [ContinuousSMul ℂˣ PUnit.{1}]
    (incl : C(A, Y)) (hincl : ∀ (t : ℂˣ) (a : A), incl (t • a) = t • incl a)
    (a0 : A) (ha0 : ∀ (t : ℂˣ), t • a0 = a0)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) Y 2)
    (hξ : (borelRestriction (ModuleCat.of ℂ ℂ) incl hincl 2).hom ξ = 0)
    (hsec : ∀ (t : ℂˣ) (p : PUnit.{1}),
      ContinuousMap.const PUnit.{1} (incl a0) (t • p) =
        t • ContinuousMap.const PUnit.{1} (incl a0) p)
    (σ : ↑(AlgebraicTopology.Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2)) :
    (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation Y 2) ℂ 2 ξ).hom
      (integralToComplexHomology (borelApproximation Y 2) 2
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} (incl a0)) hsec 2)).hom
          σ)) = 0 := by
  have hconstA : ∀ (t : ℂˣ) (p : PUnit.{1}),
      ContinuousMap.const PUnit.{1} a0 (t • p) =
        t • ContinuousMap.const PUnit.{1} a0 p :=
    fun t _ => (ha0 t).symm
  have hcomp : (borelRestriction (ModuleCat.of ℂ ℂ)
        (ContinuousMap.const PUnit.{1} (incl a0)) hsec 2).hom ξ = 0 := by
    have h := LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom
        (borelRestriction_comp (ModuleCat.of ℂ ℂ) incl hincl
          (ContinuousMap.const PUnit.{1} a0) hconstA 2)) ξ
    have h2 : (borelRestriction (ModuleCat.of ℂ ℂ)
          (ContinuousMap.const PUnit.{1} a0) hconstA 2).hom
        ((borelRestriction (ModuleCat.of ℂ ℂ) incl hincl 2).hom ξ) =
        (borelRestriction (ModuleCat.of ℂ ℂ)
          (ContinuousMap.const PUnit.{1} (incl a0)) hsec 2).hom ξ := h.symm
    rw [hξ, map_zero] at h2
    exact h2.symm
  have hnat := HodgeAtoms.singularKronecker_integralToComplexHomology_naturality
    (borelApproximationMap (ContinuousMap.const PUnit.{1} (incl a0)) hsec 2) ξ σ
  rw [← hnat]
  have h0 : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 2).map
      (borelApproximationMap (ContinuousMap.const PUnit.{1} (incl a0)) hsec 2).op).hom
      ξ = 0 := hcomp
  rw [h0]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (map_zero
    (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
      (borelApproximation PUnit.{1} 2) ℂ 2))) _

/-- The Kronecker pairing of a degree-two Borel class with a Borel section through a fixed
point of a locus equals the pairing of its Borel restriction to that locus with the same
section class in the locus: naturality of Kronecker evaluation for the two section maps,
plus functoriality of Borel restriction through the locus inclusion. -/
theorem borelSectionKroneckerEqRestrictionPairing
    {A Y : Type} [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [MulAction ℂˣ PUnit.{1}] [ContinuousSMul ℂˣ PUnit.{1}]
    (incl : C(A, Y)) (hincl : ∀ (t : ℂˣ) (a : A), incl (t • a) = t • incl a)
    (a0 : A) (ha0 : ∀ (t : ℂˣ), t • a0 = a0)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) Y 2)
    (hsec : ∀ (t : ℂˣ) (p : PUnit.{1}),
      ContinuousMap.const PUnit.{1} (incl a0) (t • p) =
        t • ContinuousMap.const PUnit.{1} (incl a0) p)
    (σ : ↑(AlgebraicTopology.Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2)) :
    (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation Y 2) ℂ 2 ξ).hom
      (integralToComplexHomology (borelApproximation Y 2) 2
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} (incl a0)) hsec 2)).hom
          σ)) =
    (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation A 2) ℂ 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) incl hincl 2).hom ξ)).hom
      (integralToComplexHomology (borelApproximation A 2) 2
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} a0)
            (fun t _ => (ha0 t).symm) 2)).hom σ)) := by
  have hconstA : ∀ (t : ℂˣ) (p : PUnit.{1}),
      ContinuousMap.const PUnit.{1} a0 (t • p) =
        t • ContinuousMap.const PUnit.{1} a0 p :=
    fun t _ => (ha0 t).symm
  have hcomp_eq : (borelRestriction (ModuleCat.of ℂ ℂ)
        (ContinuousMap.const PUnit.{1} (incl a0)) hsec 2).hom ξ =
      (borelRestriction (ModuleCat.of ℂ ℂ)
          (ContinuousMap.const PUnit.{1} a0) hconstA 2).hom
        ((borelRestriction (ModuleCat.of ℂ ℂ) incl hincl 2).hom ξ) := by
    have h := LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom
        (borelRestriction_comp (ModuleCat.of ℂ ℂ) incl hincl
          (ContinuousMap.const PUnit.{1} a0) hconstA 2)) ξ
    exact h
  have hnatY := HodgeAtoms.singularKronecker_integralToComplexHomology_naturality
    (borelApproximationMap (ContinuousMap.const PUnit.{1} (incl a0)) hsec 2) ξ σ
  have hnatA := HodgeAtoms.singularKronecker_integralToComplexHomology_naturality
    (borelApproximationMap (ContinuousMap.const PUnit.{1} a0) hconstA 2)
    ((borelRestriction (ModuleCat.of ℂ ℂ) incl hincl 2).hom ξ) σ
  rw [← hnatY, ← hnatA]
  have h0 : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 2).map
      (borelApproximationMap (ContinuousMap.const PUnit.{1} (incl a0)) hsec 2).op).hom
      ξ =
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 2).map
      (borelApproximationMap (ContinuousMap.const PUnit.{1} a0) hconstA 2).op).hom
      ((borelRestriction (ModuleCat.of ℂ ℂ) incl hincl 2).hom ξ) := hcomp_eq
  rw [h0]

/-- The infinity class `ξX = [X]` of `divisor_directions_child1`, with its three
fixed-component restrictions and its character weight: on the lattice
`L = N₁(X) × ℤ³` with coordinates `(d, k, l, m)`, `weight ξX (d, k, l, m) = k`,
the infinity-degree coordinate. Here `weight` is `masterNumericalCharacter`
composed with the inverse of `masterCurveCoordinates`, as in `child1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1.xi_weight"]
theorem divisorDirections_child1_xi_weight (hK : DegenerationHyperplaneClasses gKir) :
    let W := W[X.over,I]
    let Xt := Bl[X.over,I]
    let C := Z[X.over,I]
    letI : ModObj (Grp.X Ttor) W := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint C) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint C))
    letI := trivialTorusAction_continuousSMul (ComplexPoint C)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    let ρrest := masterBorelRestriction (R := ℂ) X.over I gKir
    let rX := (AddMonoidHom.fst _ _).comp ρrest.toRingHom.toAddMonoidHom
    let rZ := (AddMonoidHom.fst _ _).comp
      ((AddMonoidHom.snd _ _).comp ρrest.toRingHom.toAddMonoidHom)
    let rXt := (AddMonoidHom.snd _ _).comp
      ((AddMonoidHom.snd _ _).comp ρrest.toRingHom.toAddMonoidHom)
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
      (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
    let weight (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2) :
        (NX × (Fin 3 → ℤ)) →+ ℂ :=
      (masterNumericalCharacter W ξ
        (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)).comp
        ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp unpack)
    ∃ ξX : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2,
      rX (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξX) =
        -borelLambda (ComplexPoint X.over) ℂ ∧
      rZ (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξX) = 0 ∧
      rXt (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξX) = 0 ∧
      (∀ d, weight ξX d = ((d.2 0 : ℤ) : ℂ)) := by
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  obtain ⟨ξX, hX, hZ, hXt, -, -, -, -, -⟩ :=
    HodgeAtoms.divisorDirections_child2 X.over I r hr hcodim gKir hK 0
  refine ⟨ξX, hX, hZ, hXt, ?_⟩
  -- Instances on the complex points of W and its fixed components (as in the statement).
  letI : ModObj (Grp.X Ttor) W[X.over, I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over, I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over, I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X.over, I]
  letI : MulAction ℂˣ (ComplexPoint Z[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over, I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over, I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over, I])
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  have hinf := masterFixedInclusion_equivariant gKir (coprod.inl ≫ coprod.inl)
    (iF := gKir.infinityComponent) (by simp)
  have hcen := masterFixedInclusion_equivariant gKir coprod.inr
    (iF := gKir.centerComponent) (by simp)
  have hspe := masterFixedInclusion_equivariant gKir (coprod.inr ≫ coprod.inl)
    (iF := gKir.special) (by simp)
  have hρ := masterBorelRestriction_apply (R := ℂ) X.over I gKir
    (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint W[X.over, I]) k : Type)) 2 ξX)
  have hX' : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap gKir.infinityComponent)
      hinf 2).hom ξX = (-1 : ℂ) • borelLambda (ComplexPoint X.over) ℂ 2 := by
    refine DirectSum.of_injective
      (β := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X.over) k : Type)) 2 ?_
    refine (borelCohomologyRingPullback_apply_of (R := ℂ) _ hinf 2 ξX).symm.trans
      ((congrArg Prod.fst hρ).symm.trans (hX.trans ?_))
    rw [neg_one_smul, map_neg, of_borelLambda_two]
  have hZ' := (borelCohomologyRingPullback_apply_of (R := ℂ) _ hcen 2 ξX).symm.trans
    ((congrArg (fun q => q.2.1) hρ).symm.trans hZ)
  have hXt' := (borelCohomologyRingPullback_apply_of (R := ℂ) _ hspe 2 ξX).symm.trans
    ((congrArg (fun q => q.2.2) hρ).symm.trans hXt)
  intro d
  refine (masterNumericalCharacter_components X.over I r hr hcodim gKir hinf hcen hspe ξX
    (-1) 0 0 0 0 hX' (hZ'.trans ?_) (hXt'.trans ?_) d).trans ?_
  · rw [map_zero, map_zero, zero_smul, add_zero]
  · rw [map_zero, map_zero, zero_smul, add_zero]
  · ring

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions
