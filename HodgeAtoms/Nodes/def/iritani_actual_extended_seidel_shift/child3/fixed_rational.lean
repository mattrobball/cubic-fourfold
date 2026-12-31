module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates

import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.borel_independent.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.fixed_coordinates
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.projected_weight
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing

public noncomputable section

open AlgebraicTopology.Singular
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

attribute [local instance high] SubMulAction.mulAction
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- A rational curve lying in a fixed section factors in Borel homology
through the fixed point inclusion after projection. -/
theorem seidelFixedRationalBorelImage {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
    (f : Pline ⟶ E.variety.over)
    (w : ComplexPoint Y.over) (hw : ∀ s : ℂˣ, s • w = w)
    (hf : ∀ x, ∃ v : SeidelVector, E.points.symm (Point.continuousMap f x) = seidelMk k v w) :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    let p := borelApproximationMap (ContinuousMap.const (ComplexPoint Y.over) PUnit.unit)
      (fun _ _ => Subsingleton.elim _ _) 2
    let i := borelApproximationMap (ContinuousMap.const PUnit.{1} w) (fun t _ => (hw t).symm) 2
    let c := stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap f)
    let b := homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 c)
    homologyMap ℤ 2 i (homologyMap ℤ 2 p b) = b := by
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  intro p i c b
  let F := TopCat.ofHom (Point.continuousMap f)
  let A := E.toBorel φ hφ
  have hcomp : F ≫ A ≫ p ≫ i = F ≫ A := by
    apply TopCat.ext
    intro x
    change i (p (E.toBorel φ hφ (Point.continuousMap f x))) =
      E.toBorel φ hφ (Point.continuousMap f x)
    obtain ⟨v,hv⟩ := hf x
    have he := congrArg E.points hv
    rw [Homeomorph.apply_symm_apply] at he
    dsimp only [p,i]
    rw [he,E.toBorel_apply_seidelMk,borelApproximationMap_mk]
    exact borelApproximationMap_mk (ContinuousMap.const PUnit.{1} w)
      (fun t _ => (hw t).symm) 2 (φ v) PUnit.unit
  obtain ⟨u,_,hu⟩ := stableMapHomologyClass_exists_fundamental E.variety.over Unit
    (fun _ => Point.continuousMap f)
  dsimp only [b,c]
  rw [hu,Fintype.sum_unique,← IntegralKronecker.integralHomologyMap_apply,
    IntegralKronecker.homologyComparison_naturality]
  simp only [← LinearMap.comp_apply, ← homologyMap_comp, Category.assoc]
  dsimp only [F,A] at hcomp
  rw [hcomp]

/-- A fixed section cover gives a multiple of an origin when its projected
class is the same multiple of a reference class of cocharacter k. -/
theorem masterFixedRationalCoordinates (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    let W := (masterEquivariantTarget X I).over
    let p := borelApproximationMap (ContinuousMap.const (ComplexPoint W) PUnit.unit)
      (fun _ _ => Subsingleton.elim _ _) 2
    ∀ (w : ComplexPoint W) (hw : ∀ s : ℂˣ, s • w = w)
      (b₀ : borelGeneratedCurveSubgroup W)
      (b : Homology ℤ (borelApproximation (ComplexPoint W) 2) 2) (n : ℕ),
      masterCocharacterHom X I r hr hcodim g (QuotientAddGroup.mk b₀) = k →
      homologyMap ℤ 2 p b = n • homologyMap ℤ 2 p b₀.val →
      homologyMap ℤ 2 (borelApproximationMap (ContinuousMap.const PUnit.{1} w)
        (fun t _ => (hw t).symm) 2) (homologyMap ℤ 2 p b) = b →
    let coords := masterCurveCoordinates X.over I r hr hcodim g
    ∃ v : borelGeneratedCurveSubgroup W, v.val = b ∧
      ∃ a, (a = MasterCurveCoordinate.mk 0 (-k) 0 k ∨
        a = MasterCurveCoordinate.mk 0 0 (-k) k ∨
        a = MasterCurveCoordinate.mk 0 0 0 k) ∧
        coords (QuotientAddGroup.mk v) = n • a := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  intro W p w hw b₀ b n hk hn hb coords
  let i := borelApproximationMap (ContinuousMap.const PUnit.{1} w) (fun t _ => (hw t).symm) 2
  have hip : i ≫ p = 𝟙 _ := (borelApproximationMap_const_comp_singularHomology_map_id
    w 2 2 (fun t _ => (hw t).symm) (fun _ _ => Subsingleton.elim _ _)).1
  obtain ⟨v,hv,ha⟩ := masterFixedPointSectionCoordinates X.over I r hr hcodim g w hw
    (homologyMap ℤ 2 p b₀.val)
  have hp : homologyMap ℤ 2 p v.val = 1 • homologyMap ℤ 2 p b₀.val := by
    rw [one_smul, hv]
    change (homologyMap ℤ 2 p).comp (homologyMap ℤ 2 i) _ = _
    rw [← homologyMap_comp, hip, homologyMap_id]
    rfl
  have hwt := masterCocharacterHom_of_projected_multiple X I r hr hcodim g v b₀ 1 hp
  rw [one_smul,hk,masterCocharacterHom_apply] at hwt
  refine ⟨n • v,?_,coords (QuotientAddGroup.mk v),?_,?_⟩
  · rw [AddSubgroup.coe_nsmul,hv]
    rw [hn,map_nsmul] at hb
    exact hb
  · let a := coords (QuotientAddGroup.mk v)
    have he : a.cocharacter = k := by
      change masterCocharacter a = k
      exact hwt
    change a = MasterCurveCoordinate.mk 0 (-a.cocharacter) 0 a.cocharacter ∨
      a = MasterCurveCoordinate.mk 0 0 (-a.cocharacter) a.cocharacter ∨
      a = MasterCurveCoordinate.mk 0 0 0 a.cocharacter at ha
    rw [he] at ha
    exact ha
  · let Q := QuotientAddGroup.mk' (equivariantDivisorPairingKernel (ComplexPoint W)
      (borelGeneratedCurveSubgroup W))
    change coords (Q (n • v)) = n • coords (Q v)
    exact (congrArg coords (map_nsmul Q n v)).trans (map_nsmul coords n (Q v))

end HodgeAtoms
