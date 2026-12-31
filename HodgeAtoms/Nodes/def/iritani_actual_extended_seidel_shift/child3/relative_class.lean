module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.vertical_class
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.fixed_rational
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.connected_section
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.finite_labels
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.finite_projection
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.three_origins
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates.api
import TauCeti.Topology.Algebra.Projectivization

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

/-- A torus-invariant rational image is vertical or covers a fixed section. -/
theorem masterInvariantRational_relativeClass (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (E : SeidelVariety k (masterEquivariantTarget X I))
    (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
    (f : Pline ⟶ E.variety.over)
    (hf : letI := E.pointsAction
      (∀ (t : Bool → ℂˣ) (x : ComplexPoint Pline),
        ∃ y : ComplexPoint Pline, Point.continuousMap f y = t • Point.continuousMap f x)),
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    let W := (masterEquivariantTarget X I).over
    let p := borelApproximationMap (ContinuousMap.const (ComplexPoint W) PUnit.unit)
      (fun _ _ => Subsingleton.elim _ _) 2
    ∀ b₀ : borelGeneratedCurveSubgroup W,
    masterCocharacterHom X I r hr hcodim g (QuotientAddGroup.mk b₀) = k →
    (let d := stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap f)
     ∃ n : ℕ, homologyMap ℤ 2 p
       (homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 d)) =
       n • homologyMap ℤ 2 p b₀.val) →
    let coords : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over ≃+
      MasterCurveCoordinate (oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) :=
      masterCurveCoordinates X.over I r hr hcodim g
    let c := stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap f)
    ∃ b : borelGeneratedCurveSubgroup (masterEquivariantTarget X I).over,
      b.val = homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 c) ∧
      ((masterCocharacter (coords (QuotientAddGroup.mk b)) = 0 ∧
        ∃ d, QuotientAddGroup.mk b = masterOrdinaryCurveClass X I g d) ∨
       ∃ (n : ℕ) (a : MasterCurveCoordinate (oneCycleGroup X.over.left ⧸
          (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker))), (a = MasterCurveCoordinate.mk 0 (-k) 0 k ∨
        a = MasterCurveCoordinate.mk 0 0 (-k) k ∨
        a = MasterCurveCoordinate.mk 0 0 0 k) ∧
        coords (QuotientAddGroup.mk b) = n • a) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro E φ hφ f hf
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  intro W p b₀ hk hm coords c
  rcases seidelProjectionFiniteOrVertical E f with hv | hfin
  · obtain ⟨b,hb,d,hd⟩ := seidelVerticalRationalClass E φ hφ f hf hv
    rw [← masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass X I g] at hd
    refine ⟨b,hb,Or.inl ⟨?_,d,hd⟩⟩
    rw [hd]
    exact (masterCocharacterHom_apply X I r hr hcodim g _).symm.trans
      ((masterSeidel_three_origins X I r hr hcodim g k).1 d)
  let a := fun x : ComplexPoint Pline => E.points.symm (Point.continuousMap f x)
  let D := Set.range a
  have ht : ∀ t : Bool → ℂˣ, ∀ z ∈ D, t • z ∈ D := by
    rintro t _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := hf t x
    refine ⟨y,?_⟩
    unfold a
    rw [hy]
    change E.points.symm (E.points _) = _
    exact E.points.symm_apply_apply _
  have hc : IsConnected D := by
    letI : PathConnectedSpace (Projectivization ℂ (ComplexProjectiveSpace.CoordinateSpace 1)) :=
      Projectivization.instPathConnectedSpace (𝕜 := ℂ) (V := Fin 2 → ℂ)
    letI : ConnectedSpace (ComplexPoint Pline) :=
      (ComplexProjectiveSpace.surjective_projectivizationToComplexPoint (n := 1)).connectedSpace
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint
    exact isConnected_range (E.points.symm.continuous.comp (Point.continuousMap f).continuous)
  obtain ⟨w,hw,hsec⟩ := seidelConnectedFixedSection k _ D hc
    (seidelFiniteFibreLabels k _ D ht (by
      intro v
      apply ((hfin v).image a).subset
      rintro z ⟨⟨x,rfl⟩,hx⟩
      exact ⟨x,hx,rfl⟩))
  obtain ⟨n,hn⟩ := hm
  obtain ⟨b,hb,u,hu,he⟩ := masterFixedRationalCoordinates X I r hr hcodim g k w hw b₀ _ n hk hn
    (seidelFixedRationalBorelImage E φ hφ f w hw (fun x => hsec _ ⟨x,rfl⟩))
  exact ⟨b,hb,Or.inr ⟨n,u,hu,he⟩⟩

end HodgeAtoms
