module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier.cocycle
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.shift_components
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.translate
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The Chern multiplier cocycle identities for the four normal factors, bundled with the
values at zero. -/
theorem masterShiftedFourierWord_cocycles
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul _
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul _
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul _
    let uX : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))ˣ :=
      fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit
    let uZN : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))ˣ :=
      fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit
    let uZP : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))ˣ :=
      fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit
    let uXt : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ))ˣ :=
      fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit
    let MX : ℤ → LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ :=
      fun t => (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))) uX t).1.1
    let MZ : ℤ → LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ :=
      fun t => (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN t * iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-t)).1.1
    let MXt : ℤ → LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ :=
      fun t => (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ))) uXt (-t)).1.1
    (∀ t, MX t * (localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) t) (MX 1) =
      MX (t + 1)) ∧
    (∀ t, MZ t * (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t) (MZ 1) =
      MZ (t + 1)) ∧
    (∀ t, MXt t * (localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) t) (MXt 1) =
      MXt (t + 1)) ∧ MX 0 = 1 ∧ MZ 0 = 1 ∧ MXt 0 = 1 := by
  classical
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul _
  let uX : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))ˣ :=
    fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit
  let uZN : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))ˣ :=
    fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit
  let uZP : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))ˣ :=
    fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit
  let uXt : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ))ˣ :=
    fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit
  let MX : ℤ → LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ :=
    fun t => (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))) uX t).1.1
  let MZ : ℤ → LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ :=
    fun t => (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN t * iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-t)).1.1
  let MXt : ℤ → LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ :=
    fun t => (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ))) uXt (-t)).1.1
  let xoff : ℤ → masterOrdinaryCoordinateSubgroup N₁[X.over] := fun j => ⟨(0, ![j, 0, 0]), rfl⟩
  let yoff : ℤ → masterOrdinaryCoordinateSubgroup N₁[X.over] := fun j => ⟨(0, ![0, j, 0]), rfl⟩
  letI : ModObj (Grp.X T) W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let lift : ℤ → EquivariantNumericalCurveGroup W[X.over,I] :=
    fun t => (masterCurveCoordinates X.over I r hr codimension g).symm (MasterCurveCoordinate.mk 0 0 0 t)
  -- the unit values are the normal factors, with their translate rules
  have huX : ∀ c, (uX c).1.1 = masterNormalFactorX X.over c := fun c =>
    congrArg Subtype.val
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit_spec
  have huZN : ∀ c, (uZN c).1.1 =
      masterNormalFactorZNeg (ComplexPoint Z[X.over,I]) r _ c := fun c =>
    congrArg Subtype.val
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit_spec
  have huZP : ∀ c, (uZP c).1.1 = masterNormalFactorZPos X.over I c := fun c =>
    congrArg Subtype.val
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit_spec
  have huXt : ∀ c, (uXt c).1.1 = masterNormalFactorXt X.over I g c := fun c =>
    congrArg Subtype.val
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit_spec
  -- Chern cocycles for each factor
  have htX : ∀ (t c : ℤ),
      ((localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) t).toRingEquiv.toRingHom)
          ((uX c).1.1) = (uX (c + t)).1.1 := by
    intro t c
    rw [huX c, huX (c + t)]
    exact (masterNormalFactors_translate X.over I g t c).1
  have htZN : ∀ (t c : ℤ),
      ((localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t).toRingEquiv.toRingHom)
          ((uZN c).1.1) = (uZN (c + t)).1.1 := by
    intro t c
    rw [huZN c, huZN (c + t)]
    exact (masterNormalFactors_translate X.over I g t c).2.2.1 _ _
  have htZP : ∀ (t c : ℤ),
      ((localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t).toRingEquiv.toRingHom)
          ((uZP c).1.1) = (uZP (c + -t)).1.1 := by
    intro t c
    rw [huZP c, huZP (c + -t)]
    exact (masterNormalFactors_translate X.over I g t c).2.1.trans
      (congrArg (masterNormalFactorZPos X.over I) (sub_eq_add_neg c t))
  have htXt : ∀ (t c : ℤ),
      ((localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) t).toRingEquiv.toRingHom)
          ((uXt c).1.1) = (uXt (c + -t)).1.1 := by
    intro t c
    rw [huXt c, huXt (c + -t)]
    exact (masterNormalFactors_translate X.over I g t c).2.2.2.trans
      (congrArg (masterNormalFactorXt X.over I g) (sub_eq_add_neg c t))
  have hcoX : ∀ t, MX t *
        (localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) t) (MX 1) = MX (t + 1) :=
    fun t => iritaniChernMultiplier_cocycle uX _ t (htX t) 1
  have hcoZN : ∀ t, (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN t).1.1 *
        (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t)
          ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN 1).1.1) =
        (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN (t + 1)).1.1 :=
    fun t => iritaniChernMultiplier_cocycle uZN _ t (htZN t) 1
  have hcoZP : ∀ t, (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-t)).1.1 *
        (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t)
          ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-1)).1.1) =
        (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-t + -1)).1.1 :=
    fun t => iritaniChernMultiplier_cocycle uZP _ (-t) (htZP t) (-1)
  have hcoXt : ∀ t, (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ))) uXt (-t)).1.1 *
        (localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) t)
          ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ))) uXt (-1)).1.1) =
        (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ))) uXt (-t + -1)).1.1 :=
    fun t => iritaniChernMultiplier_cocycle uXt _ (-t) (htXt t) (-1)
  have hZval : ∀ s, MZ s = (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN s).1.1 *
      (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-s)).1.1 := fun s => by
    show ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN s * iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-s)).1.1) = _
    rw [Units.val_mul]
    rfl
  have hcoZ : ∀ t, MZ t *
        (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t) (MZ 1) =
        MZ (t + 1) := by
    intro t
    have hcomm : Commute ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-t)).1.1)
        ((localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t)
          ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN 1).1.1)) := by
      let z : Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ) :=
        (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-t)).1
      exact (Subring.mem_center_iff.mp z.2 _).symm
    calc MZ t * (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t) (MZ 1)
        = ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN t).1.1 *
            (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t)
              ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN 1).1.1)) *
          ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-t)).1.1 *
            (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t)
              ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-1)).1.1)) := by
          rw [hZval t, hZval 1, map_mul, Commute.mul_mul_mul_comm hcomm]
      _ = (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN (t + 1)).1.1 *
            (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-(t + 1))).1.1 := by
          rw [hcoZN t, hcoZP t, show (-t + -1 : ℤ) = -(t + 1) by ring]
      _ = MZ (t + 1) := (hZval (t + 1)).symm
  have hcoXt' : ∀ t, MXt t *
        (localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) t) (MXt 1) =
        MXt (t + 1) := by
    intro t
    show (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ))) uXt (-t)).1.1 *
        (localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) t)
          ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ))) uXt (-1)).1.1) =
        (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ))) uXt (-(t + 1))).1.1
    rw [hcoXt t, show (-t + -1 : ℤ) = -(t + 1) by ring]
  have hMX0 : MX 0 = 1 := rfl
  have hMZ0 : MZ 0 = 1 := by
    have h1 : iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN 0 = 1 := rfl
    have h2 : iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP 0 = 1 := rfl
    show ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN 0 * iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-0)).1.1) = 1
    simp only [neg_zero, h1, h2, Units.val_mul, Units.val_one, Subring.coe_mul, Subring.coe_one,
      mul_one]
  have hMXt0 : MXt 0 = 1 := rfl
  -- offsets add
  exact ⟨hcoX, hcoZ, hcoXt', hMX0, hMZ0, hMXt0⟩

/-- Equality of the ambient Givental shift series at successive pure cocharacter shifts,
given equality of the shifted words. -/
theorem masterShiftedFourierWord_shift_series
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) {M : Type}
    (R R' : M → localizedRationalGiventalSpace X.over I r hr codimension g ω)
    (h : masterShiftedFourierWord X I r hr codimension g ω 0 1 R =
      masterShiftedFourierWord X I r hr codimension g ω 0 0 R') (k : ℤ) (mm : M) :
    (iritaniGiventalShift X.over I r hr codimension g ω
        ((masterCurveCoordinates X.over I r hr codimension g).symm
          (MasterCurveCoordinate.mk 0 0 0 (k + 1))) (R mm)).val =
      (iritaniGiventalShift X.over I r hr codimension g ω
        ((masterCurveCoordinates X.over I r hr codimension g).symm
          (MasterCurveCoordinate.mk 0 0 0 k)) (R' mm)).val := by
  classical
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul _
  let uX : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))ˣ :=
    fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit
  let uZN : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))ˣ :=
    fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit
  let uZP : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))ˣ :=
    fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit
  let uXt : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ))ˣ :=
    fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit
  let MX : ℤ → LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ :=
    fun t => (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))) uX t).1.1
  let MZ : ℤ → LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ :=
    fun t => (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN t * iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-t)).1.1
  let MXt : ℤ → LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ :=
    fun t => (iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ))) uXt (-t)).1.1
  let xoff : ℤ → masterOrdinaryCoordinateSubgroup N₁[X.over] := fun j => ⟨(0, ![j, 0, 0]), rfl⟩
  let yoff : ℤ → masterOrdinaryCoordinateSubgroup N₁[X.over] := fun j => ⟨(0, ![0, j, 0]), rfl⟩
  letI : ModObj (Grp.X T) W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let lift : ℤ → EquivariantNumericalCurveGroup W[X.over,I] :=
    fun t => (masterCurveCoordinates X.over I r hr codimension g).symm (MasterCurveCoordinate.mk 0 0 0 t)
  obtain ⟨hcoX, hcoZ, hcoXt', -, -, -⟩ :=
    masterShiftedFourierWord_cocycles X I r hr codimension g
  have hMX0 : MX 0 = 1 := rfl
  have hMZ0 : MZ 0 = 1 := by
    have h1 : iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN 0 = 1 := rfl
    have h2 : iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP 0 = 1 := rfl
    show ((iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZN 0 * iritaniChernMultiplier (R := (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ))) uZP (-0)).1.1) = 1
    simp only [neg_zero, h1, h2, Units.val_mul, Units.val_one, Subring.coe_mul, Subring.coe_one,
      mul_one]
  have hMXt0 : MXt 0 = 1 := rfl
  have hxoff : ∀ t, xoff t + xoff 1 = xoff (t + 1) := by
    intro t
    apply Subtype.ext
    show ((0, ![t, 0, 0]) + (0, ![1, 0, 0]) : N₁[X.over] × (Fin 3 → ℤ)) = (0, ![t + 1, 0, 0])
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp
  have hyoff : ∀ t, yoff t + yoff 1 = yoff (t + 1) := by
    intro t
    apply Subtype.ext
    show ((0, ![0, t, 0]) + (0, ![0, 1, 0]) : N₁[X.over] × (Fin 3 → ℤ)) = (0, ![0, t + 1, 0])
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp
  have hx0 : xoff 0 = 0 := by
    apply Subtype.ext
    show ((0, ![0, 0, 0]) : N₁[X.over] × (Fin 3 → ℤ)) = 0
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  have hy0 : yoff 0 = 0 := by
    apply Subtype.ext
    show ((0, ![0, 0, 0]) : N₁[X.over] × (Fin 3 → ℤ)) = 0
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  -- the shift at 1 equals the shift at 0 of the shifted input, as ambient series
  have h01 : ∀ mm, (iritaniGiventalShift X.over I r hr codimension g ω (lift 1) (R mm)).val =
      (iritaniGiventalShift X.over I r hr codimension g ω (lift 0) (R' mm)).val := by
    intro mm
    ext d
    have hw := congrFun (congrFun h d) mm
    rw [masterShiftedFourierWord_apply, masterShiftedFourierWord_apply] at hw
    simpa using hw
  -- fixed-component formulas from the spec
  have hspec : ∀ (t : ℤ) (mm : M) (d : masterOrdinaryCoordinateSubgroup N₁[X.over]),
      ((masterBorelRestrictionHom X.over I g
          ((iritaniGiventalShift X.over I r hr codimension g ω (lift t) (R mm)).val.coeff d)).1 =
        MX t * (localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) t)
          ((masterBorelRestrictionHom X.over I g
            ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R mm)).coeff
              (d - xoff t))).1) ∧
      (masterBorelRestrictionHom X.over I g
          ((iritaniGiventalShift X.over I r hr codimension g ω (lift t) (R mm)).val.coeff d)).2.1 =
        MZ t * (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t)
          ((masterBorelRestrictionHom X.over I g
            ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R mm)).coeff
              (d - yoff t))).2.1) ∧
      (masterBorelRestrictionHom X.over I g
          ((iritaniGiventalShift X.over I r hr codimension g ω (lift t) (R mm)).val.coeff d)).2.2 =
        MXt t * (localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) t)
          ((masterBorelRestrictionHom X.over I g
            ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R mm)).coeff
              d)).2.2) ∧
      (masterBorelRestrictionHom X.over I g
          ((iritaniGiventalShift X.over I r hr codimension g ω (lift t) (R' mm)).val.coeff d)).1 =
        MX t * (localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) t)
          ((masterBorelRestrictionHom X.over I g
            ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' mm)).coeff
              (d - xoff t))).1) ∧
      (masterBorelRestrictionHom X.over I g
          ((iritaniGiventalShift X.over I r hr codimension g ω (lift t) (R' mm)).val.coeff d)).2.1 =
        MZ t * (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t)
          ((masterBorelRestrictionHom X.over I g
            ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' mm)).coeff
              (d - yoff t))).2.1) ∧
      (masterBorelRestrictionHom X.over I g
          ((iritaniGiventalShift X.over I r hr codimension g ω (lift t) (R' mm)).val.coeff d)).2.2 =
        MXt t * (localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) t)
          ((masterBorelRestrictionHom X.over I g
            ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' mm)).coeff
              d)).2.2)) := by
    intro t mm d
    have h1 := ((masterPureCocharacterFixedRestrictionsSpec_def X.over I r hr codimension g ω t
      (R mm) _).mp
        (masterPureCocharacterFixedRestrictions X.over I r hr codimension g ω t (R mm))).2 d
    have h2 := ((masterPureCocharacterFixedRestrictionsSpec_def X.over I r hr codimension g ω t
      (R' mm) _).mp
        (masterPureCocharacterFixedRestrictions X.over I r hr codimension g ω t (R' mm))).2 d
    exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩
  -- the input relation at each component
  have hKX : ∀ (mm : M) (e : masterOrdinaryCoordinateSubgroup N₁[X.over]),
      (masterBorelRestrictionHom X.over I g
          ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' mm)).coeff e)).1 =
        MX 1 * (localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) 1)
          ((masterBorelRestrictionHom X.over I g
            ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R mm)).coeff
              (e - xoff 1))).1) := by
    intro mm e
    calc (masterBorelRestrictionHom X.over I g
            ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' mm)).coeff e)).1
        = (masterBorelRestrictionHom X.over I g
            ((iritaniGiventalShift X.over I r hr codimension g ω (lift 0) (R' mm)).val.coeff e)).1 := by
          rw [(hspec 0 mm e).2.2.2.1, hMX0, one_mul,
            (trivialActionLocalizedHom_spec (ComplexPoint X.over) (fun _ _ => rfl)).2.2.2.1, hx0,
            sub_zero]
      _ = (masterBorelRestrictionHom X.over I g
            ((iritaniGiventalShift X.over I r hr codimension g ω (lift 1) (R mm)).val.coeff e)).1 :=
          congrArg (fun v => (masterBorelRestrictionHom X.over I g v).1) (congrArg (fun s => s.coeff e) (h01 mm).symm)
      _ = _ := (hspec 1 mm e).1
  have hKZ : ∀ (mm : M) (e : masterOrdinaryCoordinateSubgroup N₁[X.over]),
      (masterBorelRestrictionHom X.over I g
          ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' mm)).coeff e)).2.1 =
        MZ 1 * (localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) 1)
          ((masterBorelRestrictionHom X.over I g
            ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R mm)).coeff
              (e - yoff 1))).2.1) := by
    intro mm e
    calc (masterBorelRestrictionHom X.over I g
            ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' mm)).coeff e)).2.1
        = (masterBorelRestrictionHom X.over I g
            ((iritaniGiventalShift X.over I r hr codimension g ω (lift 0) (R' mm)).val.coeff e)).2.1 := by
          rw [(hspec 0 mm e).2.2.2.2.1, hMZ0, one_mul,
            (trivialActionLocalizedHom_spec (ComplexPoint Z[X.over,I]) (fun _ _ => rfl)).2.2.2.1,
            hy0, sub_zero]
      _ = (masterBorelRestrictionHom X.over I g
            ((iritaniGiventalShift X.over I r hr codimension g ω (lift 1) (R mm)).val.coeff e)).2.1 :=
          congrArg (fun v => (masterBorelRestrictionHom X.over I g v).2.1) (congrArg (fun s => s.coeff e) (h01 mm).symm)
      _ = _ := (hspec 1 mm e).2.1
  have hKXt : ∀ (mm : M) (e : masterOrdinaryCoordinateSubgroup N₁[X.over]),
      (masterBorelRestrictionHom X.over I g
          ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' mm)).coeff e)).2.2 =
        MXt 1 * (localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) 1)
          ((masterBorelRestrictionHom X.over I g
            ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R mm)).coeff
              e)).2.2) := by
    intro mm e
    calc (masterBorelRestrictionHom X.over I g
            ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' mm)).coeff e)).2.2
        = (masterBorelRestrictionHom X.over I g
            ((iritaniGiventalShift X.over I r hr codimension g ω (lift 0) (R' mm)).val.coeff e)).2.2 := by
          rw [(hspec 0 mm e).2.2.2.2.2, hMXt0, one_mul,
            (trivialActionLocalizedHom_spec (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl)).2.2.2.1]
      _ = (masterBorelRestrictionHom X.over I g
            ((iritaniGiventalShift X.over I r hr codimension g ω (lift 1) (R mm)).val.coeff e)).2.2 :=
          congrArg (fun v => (masterBorelRestrictionHom X.over I g v).2.2) (congrArg (fun s => s.coeff e) (h01 mm).symm)
      _ = _ := (hspec 1 mm e).2.2.1
  -- generic component key
  have key : ∀ {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (gam : LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ →
        LocalizedBorelLoopCohomology F ℂ)
      (Tt : ℤ → LocalizedBorelLoopCohomology F ℂ → LocalizedBorelLoopCohomology F ℂ)
      (Mv : ℤ → LocalizedBorelLoopCohomology F ℂ)
      (off : ℤ → masterOrdinaryCoordinateSubgroup N₁[X.over])
      (hcoc : ∀ t, Mv t * Tt t (Mv 1) = Mv (t + 1))
      (hTcomp : ∀ (t : ℤ) (x : LocalizedBorelLoopCohomology F ℂ), Tt t (Tt 1 x) = Tt (t + 1) x)
      (hTmul : ∀ (t : ℤ) (x y : LocalizedBorelLoopCohomology F ℂ), Tt t (x * y) = Tt t x * Tt t y)
      (hoff : ∀ t, off t + off 1 = off (t + 1))
      (hcompR : ∀ (t : ℤ) (mm : M) (d : masterOrdinaryCoordinateSubgroup N₁[X.over]),
        gam ((iritaniGiventalShift X.over I r hr codimension g ω (lift t) (R mm)).val.coeff d) =
          Mv t * Tt t (gam ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω
            (R mm)).coeff (d - off t))))
      (hcompR' : ∀ (t : ℤ) (mm : M) (d : masterOrdinaryCoordinateSubgroup N₁[X.over]),
        gam ((iritaniGiventalShift X.over I r hr codimension g ω (lift t) (R' mm)).val.coeff d) =
          Mv t * Tt t (gam ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω
            (R' mm)).coeff (d - off t))))
      (hK : ∀ (mm : M) (e : masterOrdinaryCoordinateSubgroup N₁[X.over]),
        gam ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R' mm)).coeff e) =
          Mv 1 * Tt 1 (gam ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω
            (R mm)).coeff (e - off 1))))
      (mm : M) (d : masterOrdinaryCoordinateSubgroup N₁[X.over]),
      gam ((iritaniGiventalShift X.over I r hr codimension g ω (lift (k + 1)) (R mm)).val.coeff d) =
        gam ((iritaniGiventalShift X.over I r hr codimension g ω (lift k) (R' mm)).val.coeff d) := by
    intro F _ _ _ gam Tt Mv off hcoc hTcomp hTmul hoff hcompR hcompR' hK mm d
    rw [hcompR (k + 1) mm d, hcompR' k mm d, hK mm (d - off k), hTmul, hTcomp, sub_sub, hoff,
      ← hcoc k, mul_assoc]
  -- assembly by coefficients and restrictions
  have hseries : ∀ mm, (iritaniGiventalShift X.over I r hr codimension g ω (lift (k + 1))
        (R mm)).val =
      (iritaniGiventalShift X.over I r hr codimension g ω (lift k) (R' mm)).val := by
    intro mm
    ext d
    apply (masterBorelRestrictionEquiv X.over I r hr codimension g).injective
    rw [masterBorelRestrictionEquiv_apply, masterBorelRestrictionEquiv_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact key (fun v => (masterBorelRestrictionHom X.over I g v).1)
        (fun t => localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) t) MX xoff hcoX
        (fun t x => (trivialActionLocalizedHom_spec (ComplexPoint X.over)
          (fun _ _ => rfl)).2.2.2.2.1 t 1 x)
        (fun t x y => map_mul _ x y) hxoff
        (fun t mm' d' => (hspec t mm' d').1) (fun t mm' d' => (hspec t mm' d').2.2.2.1)
        (fun mm' e => hKX mm' e) mm d
    · exact key (fun v => (masterBorelRestrictionHom X.over I g v).2.1)
        (fun t => localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t) MZ yoff
        hcoZ
        (fun t x => (trivialActionLocalizedHom_spec (ComplexPoint Z[X.over,I])
          (fun _ _ => rfl)).2.2.2.2.1 t 1 x)
        (fun t x y => map_mul _ x y) hyoff
        (fun t mm' d' => (hspec t mm' d').2.1) (fun t mm' d' => (hspec t mm' d').2.2.2.2.1)
        (fun mm' e => hKZ mm' e) mm d
    · exact key (fun v => (masterBorelRestrictionHom X.over I g v).2.2)
        (fun t => localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) t) MXt
        (fun _ => 0) hcoXt'
        (fun t x => (trivialActionLocalizedHom_spec (ComplexPoint Bl[X.over,I])
          (fun _ _ => rfl)).2.2.2.2.1 t 1 x)
        (fun t x y => map_mul _ x y) (fun t => by simp)
        (fun t mm' d' => by simpa using (hspec t mm' d').2.2.1)
        (fun t mm' d' => by simpa using (hspec t mm' d').2.2.2.2.2)
        (fun mm' e => by simpa using hKXt mm' e) mm d

  exact hseries mm

theorem masterShiftedFourierWord_shift_succ
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) {M : Type}
    (o : masterOrdinaryCoordinateSubgroup N₁[X.over]) (k : ℤ)
    (R R' : M → localizedRationalGiventalSpace X.over I r hr codimension g ω)
    (h : masterShiftedFourierWord X I r hr codimension g ω 0 1 R =
      masterShiftedFourierWord X I r hr codimension g ω 0 0 R') :
    masterShiftedFourierWord X I r hr codimension g ω o (k + 1) R =
      masterShiftedFourierWord X I r hr codimension g ω o k R' := by
  funext l mm
  calc masterShiftedFourierWord X I r hr codimension g ω o (k + 1) R l mm
      = ((iritaniGiventalShift X.over I r hr codimension g ω
          ((masterCurveCoordinates X.over I r hr codimension g).symm
            (MasterCurveCoordinate.mk 0 0 0 (k + 1))) (R mm)).val.coeff (l - o)) :=
        masterShiftedFourierWord_apply X I r hr codimension g ω o (k + 1) R l mm
    _ = ((iritaniGiventalShift X.over I r hr codimension g ω
          ((masterCurveCoordinates X.over I r hr codimension g).symm
            (MasterCurveCoordinate.mk 0 0 0 k)) (R' mm)).val.coeff (l - o)) :=
        congrArg (fun s => s.coeff (l - o))
          (masterShiftedFourierWord_shift_series X I r hr codimension g ω R R' h k mm)
    _ = masterShiftedFourierWord X I r hr codimension g ω o k R' l mm :=
        (masterShiftedFourierWord_apply X I r hr codimension g ω o k R' l mm).symm

end HodgeAtoms
