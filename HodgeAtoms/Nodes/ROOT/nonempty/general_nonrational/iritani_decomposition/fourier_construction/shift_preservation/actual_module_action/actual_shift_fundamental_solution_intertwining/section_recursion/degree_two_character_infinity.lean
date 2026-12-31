module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.borel_component_restriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.character
import HodgeAtoms.Nodes.«def».iritani.master_infinity_weight_class

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- There is an equivariant class of degree two of the master space whose character is one on the
fibre class of the projection to the base and zero on the exceptional class. -/
@[blueprint "HodgeAtoms.masterCurveDegreeTwoCharacter_infinity"]
theorem masterCurveDegreeTwoCharacter_infinity :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2,
      masterCurveDegreeTwoCharacter X I r hr hcodim g ξ (MasterCurveCoordinate.mk 0 1 0 0) = 1 ∧
      masterCurveDegreeTwoCharacter X I r hr hcodim g ξ (MasterCurveCoordinate.mk 0 0 1 0) = 0 := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : ModObj (Grp.X T) (masterBlowup X.over I) := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    complexPoint_continuousSMul _
  letI : ModObj (Grp.X T) (Over.mk (ProjectiveSpace.toBase (Fin 2) S)) :=
    projectiveLineChartAction (k := ℂ) (index := Fin 1)
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T)
      (ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin 2) S))) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin 2) S))) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin 2) S))) :=
    complexPoint_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  obtain ⟨hpr, u, hu⟩ := exists_master_infinity_weight_class X.over I g
  set ξ := (borelRestriction (ModuleCat.of ℂ ℂ)
    (Point.continuousMap (masterBlowupBlowdown X.over I ≫
      snd X.over (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))) hpr 2).hom u with hξdef
  have hjX : ∀ (t : ℂˣ) (x : ComplexPoint X.over),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hjZ : ∀ (t : ℂˣ) (z : ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))),
      Point.continuousMap g.centerComponent (t • z) =
        t • Point.continuousMap g.centerComponent z :=
    masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
  have hjT : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))),
      Point.continuousMap g.special (t • y) =
        t • Point.continuousMap g.special y :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp)
  have hrestr := masterBorelRestriction_apply X.over I g
    (borelCohomologyRingPullback (R := ℂ)
      (Point.continuousMap (masterBlowupBlowdown X.over I ≫
        snd X.over (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))) hpr
      (DirectSum.lof ℂ ℕ _ 2 u))
  rw [hu] at hrestr
  have hX0 : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hjX
      (borelCohomologyRingPullback (R := ℂ)
        (Point.continuousMap (masterBlowupBlowdown X.over I ≫
          snd X.over (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))) hpr
        (DirectSum.lof ℂ ℕ _ 2 u)) = 0 :=
    (congrArg Prod.fst hrestr).symm
  have hZ1 : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hjZ
      (borelCohomologyRingPullback (R := ℂ)
        (Point.continuousMap (masterBlowupBlowdown X.over I ≫
          snd X.over (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))) hpr
        (DirectSum.lof ℂ ℕ _ 2 u)) =
      borelLambda (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ :=
    (congrArg (fun t => t.2.1) hrestr).symm
  have hT1 : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hjT
      (borelCohomologyRingPullback (R := ℂ)
        (Point.continuousMap (masterBlowupBlowdown X.over I ≫
          snd X.over (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))) hpr
        (DirectSum.lof ℂ ℕ _ 2 u)) =
      borelLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ :=
    (congrArg (fun t => t.2.2) hrestr).symm
  have key : ∀ {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (htriv : ∀ (t : ℂˣ) (y : F), t • y = y)
      (f : C(F, ComplexPoint (masterBlowup X.over I)))
      (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y) (c : ℂ),
      borelCohomologyRingPullback (R := ℂ) f hf
        (borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap (masterBlowupBlowdown X.over I ≫
            snd X.over (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))) hpr
          (DirectSum.lof ℂ ℕ _ 2 u)) = c • borelLambda F ℂ →
      DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom ξ) =
        ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
          ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type))
            2 0) + c • borelLambda F ℂ := by
    intro F _ _ _ htriv f hf c hc
    rw [borelCohomologyRingPullback_apply_of _ hpr 2 u, ← hξdef,
      borelCohomologyRingPullback_apply_of f hf 2 ξ] at hc
    rw [DirectSum.lof_eq_of] at hc
    rw [hc]
    simp
  have hdecompX := key (fun _ _ => rfl) (Point.continuousMap g.infinityComponent) hjX 0
    (by simpa using hX0)
  have hdecompZ := key (fun _ _ => rfl) (Point.continuousMap g.centerComponent) hjZ 1
    (by simpa using hZ1)
  have hdecompT := key (fun _ _ => rfl) (Point.continuousMap g.special) hjT 1
    (by simpa using hT1)
  have hXr : ∀ x, ∀ hp : ∀ (t : ℂˣ) (q : PUnit.{1}),
        ContinuousMap.const PUnit.{1} (Point.continuousMap g.infinityComponent x) (t • q) =
          t • ContinuousMap.const PUnit.{1} (Point.continuousMap g.infinityComponent x) q,
      (borelRestriction (ModuleCat.of ℂ ℂ)
        (ContinuousMap.const PUnit.{1} (Point.continuousMap g.infinityComponent x)) hp 2).hom ξ =
        (0 : ℂ) • borelLambda PUnit.{1} ℂ 2 := fun x hp =>
    borelRestriction_point_of_component (fun _ _ => rfl)
      (Point.continuousMap g.infinityComponent) hjX ξ 0 0 hdecompX x hp
  have hZr : ∀ z, ∀ hp : ∀ (t : ℂˣ) (q : PUnit.{1}),
        ContinuousMap.const PUnit.{1} (Point.continuousMap g.centerComponent z) (t • q) =
          t • ContinuousMap.const PUnit.{1} (Point.continuousMap g.centerComponent z) q,
      (borelRestriction (ModuleCat.of ℂ ℂ)
        (ContinuousMap.const PUnit.{1} (Point.continuousMap g.centerComponent z)) hp 2).hom ξ =
        (1 : ℂ) • borelLambda PUnit.{1} ℂ 2 := fun z hp =>
    borelRestriction_point_of_component (fun _ _ => rfl)
      (Point.continuousMap g.centerComponent) hjZ ξ 0 1 hdecompZ z hp
  have hTr : ∀ y, ∀ hp : ∀ (t : ℂˣ) (q : PUnit.{1}),
        ContinuousMap.const PUnit.{1} (Point.continuousMap g.special y) (t • q) =
          t • ContinuousMap.const PUnit.{1} (Point.continuousMap g.special y) q,
      (borelRestriction (ModuleCat.of ℂ ℂ)
        (ContinuousMap.const PUnit.{1} (Point.continuousMap g.special y)) hp 2).hom ξ =
        (1 : ℂ) • borelLambda PUnit.{1} ℂ 2 := fun y hp =>
    borelRestriction_point_of_component (fun _ _ => rfl)
      (Point.continuousMap g.special) hjT ξ 0 1 hdecompT y hp
  have hrestr0 : (borelRestriction (ModuleCat.of ℂ ℂ)
      (Point.continuousMap g.infinityComponent) hjX 2).hom ξ = 0 := by
    have h0 := hX0
    rw [borelCohomologyRingPullback_apply_of _ hpr 2 u, ← hξdef,
      borelCohomologyRingPullback_apply_of _ hjX 2 ξ] at h0
    have h2 := congrArg (fun v => v 2) h0
    simpa [DirectSum.lof_eq_of] using h2
  have hfibre : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (Point.continuousMap g.infinityComponent) ≫
        borelFibreInclusion (ComplexPoint (masterBlowup X.over I)) 2) 2).hom ξ = 0 :=
    borelFibre_eq_zero_of_restriction _ hjX ξ 0 (by simp [hrestr0])
  have hcoord := masterNumericalCharacter_coordinates X.over I r hr hcodim g ξ 0 1 1
    hXr hZr hTr hfibre
  have e1 := hcoord (0, ![1, 0, 0])
  have e2 := hcoord (0, ![0, 1, 0])
  simp at e1 e2
  refine ⟨ξ, ?_, ?_⟩
  · refine (masterCurveDegreeTwoCharacter_apply X I r hr hcodim g ξ
      (MasterCurveCoordinate.mk 0 1 0 0)).trans ?_
    exact e1
  · refine (masterCurveDegreeTwoCharacter_apply X I r hr hcodim g ξ
      (MasterCurveCoordinate.mk 0 0 1 0)).trans ?_
    exact e2

end HodgeAtoms
