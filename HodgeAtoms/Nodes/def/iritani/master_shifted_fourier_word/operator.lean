module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.operator.components
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_word_shift
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier.cocycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.shift_components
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

/-- A central unit commutes with every element. -/
private theorem central_unit_comm {P : Type*} [Ring P] (u : (Subring.center P)ˣ) (x : P) :
    x * u.1.1 = u.1.1 * x :=
  Subring.mem_center_iff.mp u.1.2 x

/-- The three fixed components of the shift by a pure cocharacter class, with the central factors
written out. -/
private theorem masterShift_spec
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) :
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
    ∀ (k : ℤ) (R : localizedRationalGiventalSpace X.over I r hr codimension g ω)
      (d : masterOrdinaryCoordinateSubgroup N₁[X.over]),
      (masterBorelRestrictionHom X.over I g ((iritaniGiventalShift X.over I r hr codimension g ω (lift k) R).val.coeff d)).1 =
      MX k * localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
        (masterBorelRestrictionHom X.over I g ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω R).coeff
          (d - xoff k))).1 ∧
      (masterBorelRestrictionHom X.over I g ((iritaniGiventalShift X.over I r hr codimension g ω (lift k) R).val.coeff d)).2.1 =
      MZ k * localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) k
        (masterBorelRestrictionHom X.over I g ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω R).coeff
          (d - yoff k))).2.1 ∧
      (masterBorelRestrictionHom X.over I g ((iritaniGiventalShift X.over I r hr codimension g ω (lift k) R).val.coeff d)).2.2 =
      MXt k * localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) k
        (masterBorelRestrictionHom X.over I g ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω R).coeff
          (d - 0))).2.2 := by
  intro uX uZN uZP uXt MX MZ MXt xoff yoff lift k R d
  have h1 := ((masterPureCocharacterFixedRestrictionsSpec_def X.over I r hr codimension g ω k
    R _).mp (masterPureCocharacterFixedRestrictions X.over I r hr codimension g ω k R)).2 d
  rw [sub_zero]
  exact h1

/-- The shift by a pure cocharacter class on the three fixed components: each component of the
shifted series is the translate of the corresponding component of the input, multiplied by a central
factor, and the factors satisfy the cocycle rule. -/
private theorem masterShift_components
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul _
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul _
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul _
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    ∃ (ρ : LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ ≃ₗ[ℂ]
        LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ)
      (MX : ℤ → LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)
      (MZ : ℤ → LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)
      (MXt : ℤ → LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ)
      (xoff yoff : ℤ → masterOrdinaryCoordinateSubgroup N₁[X.over]),
      (∀ v, ρ v = masterBorelRestrictionHom X.over I g v) ∧
      (MX 0 = 1 ∧ MZ 0 = 1 ∧ MXt 0 = 1) ∧
      ((∀ t x, x * MX t = MX t * x) ∧ (∀ t x, x * MZ t = MZ t * x) ∧
        ∀ t x, x * MXt t = MXt t * x) ∧
      ((∀ t, MX t * localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) t (MX 1) =
          MX (t + 1)) ∧
        (∀ t, MZ t * localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t (MZ 1) =
          MZ (t + 1)) ∧
        ∀ t, MXt t * localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) t
          (MXt 1) = MXt (t + 1)) ∧
      ((∀ s t, xoff (s + t) = xoff s + xoff t) ∧ ∀ s t, yoff (s + t) = yoff s + yoff t) ∧
      ∀ (k : ℤ) (R : localizedRationalGiventalSpace X.over I r hr codimension g ω) (d : masterOrdinaryCoordinateSubgroup N₁[X.over]),
        (masterBorelRestrictionHom X.over I g ((iritaniGiventalShift X.over I r hr codimension g ω
        ((masterCurveCoordinates X.over I r hr codimension g).symm (MasterCurveCoordinate.mk 0 0 0 k)) R).val.coeff d)).1 =
          MX k * localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
            (masterBorelRestrictionHom X.over I g ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω R).coeff (d - xoff k))).1 ∧
        (masterBorelRestrictionHom X.over I g ((iritaniGiventalShift X.over I r hr codimension g ω
        ((masterCurveCoordinates X.over I r hr codimension g).symm (MasterCurveCoordinate.mk 0 0 0 k)) R).val.coeff d)).2.1 =
          MZ k * localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) k
            (masterBorelRestrictionHom X.over I g ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω R).coeff (d - yoff k))).2.1 ∧
        (masterBorelRestrictionHom X.over I g ((iritaniGiventalShift X.over I r hr codimension g ω
        ((masterCurveCoordinates X.over I r hr codimension g).symm (MasterCurveCoordinate.mk 0 0 0 k)) R).val.coeff d)).2.2 =
          MXt k * localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) k
            (masterBorelRestrictionHom X.over I g ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω R).coeff (d - 0))).2.2 := by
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
  obtain ⟨hcoX, hcoZ, hcoXt, hMX0, hMZ0, hMXt0⟩ :=
    masterShiftedFourierWord_cocycles X I r hr codimension g
  have hxoff : ∀ s t, xoff (s + t) = xoff s + xoff t := by
    intro s t
    apply Subtype.ext
    show ((0, ![s + t, 0, 0]) : N₁[X.over] × (Fin 3 → ℤ)) = (0, ![s, 0, 0]) + (0, ![t, 0, 0])
    refine Prod.ext (add_zero _).symm ?_
    funext i
    fin_cases i <;> simp
  have hyoff : ∀ s t, yoff (s + t) = yoff s + yoff t := by
    intro s t
    apply Subtype.ext
    show ((0, ![0, s + t, 0]) : N₁[X.over] × (Fin 3 → ℤ)) = (0, ![0, s, 0]) + (0, ![0, t, 0])
    refine Prod.ext (add_zero _).symm ?_
    funext i
    fin_cases i <;> simp
  let ρ := (masterBorelRestrictionEquiv X.over I r hr codimension g).toLinearEquiv.restrictScalars ℂ
  have hρ : ∀ v, ρ v = masterBorelRestrictionHom X.over I g v := fun v =>
    masterBorelRestrictionEquiv_apply X.over I r hr codimension g v
  have hspec := masterShift_spec X I r hr codimension g ω
  have hcX : ∀ t x, x * MX t = MX t * x := fun t x => central_unit_comm _ x
  have hcZ : ∀ t x, x * MZ t = MZ t * x := fun t x => central_unit_comm _ x
  have hcXt : ∀ t x, x * MXt t = MXt t * x := fun t x => central_unit_comm _ x
  refine ⟨ρ, MX, MZ, MXt, xoff, yoff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · with_reducible exact hρ
  · with_reducible exact ⟨hMX0, hMZ0, hMXt0⟩
  · with_reducible exact ⟨hcX, hcZ, hcXt⟩
  · with_reducible exact ⟨hcoX, hcoZ, hcoXt⟩
  · with_reducible exact ⟨hxoff, hyoff⟩
  · exact hspec

/-- The coefficients of the shifts by pure cocharacter classes are values of linear operators. -/
private theorem masterShift_operator
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (M : Type) :
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
    let V := L → M → LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ
    let Sh : ℤ → localizedRationalGiventalSpace X.over I r hr codimension g ω → L →
        LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ := fun k R d =>
      (iritaniGiventalShift X.over I r hr codimension g ω
        ((masterCurveCoordinates X.over I r hr codimension g).symm (MasterCurveCoordinate.mk 0 0 0 k)) R).val.coeff d
    (∀ (R : localizedRationalGiventalSpace X.over I r hr codimension g ω) (d : L),
      Sh 0 R d = (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω R).coeff d) ∧
    ∃ Ψ : L → ℤ → V →ₗ[ℂ] V,
      (∀ o k o' k' v, Ψ o k (Ψ o' k' v) = Ψ (o + o') (k + k') v) ∧
      ∀ (o : L) (k : ℤ) (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω),
        (fun d i => Sh k (R i) (d - o)) = Ψ o k (fun d i => Sh 0 (R i) (d - 0)) := by
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul _
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  obtain ⟨ρ, MX, MZ, MXt, xoff, yoff, hρ, ⟨hMX0, hMZ0, hMXt0⟩, ⟨hcX, hcZ, hcXt⟩, ⟨hcoX, hcoZ, hcoXt⟩,
    ⟨hxoff, hyoff⟩, hspec⟩ := masterShift_components X I r hr codimension g ω
  have hT := trivialActionLocalizedHom_spec (ComplexPoint X.over) (fun _ _ => rfl)
  have hTZ := trivialActionLocalizedHom_spec (ComplexPoint Z[X.over,I]) (fun _ _ => rfl)
  have hTB := trivialActionLocalizedHom_spec (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl)
  exact exists_word_operator_of_components (I := M) ρ
    (fun t => localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) t)
    (fun t => localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t)
    (fun t => localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) t)
    MX MZ MXt xoff yoff (fun _ => 0)
    hT.2.2.2.2.1 hTZ.2.2.2.2.1 hTB.2.2.2.2.1 hT.2.2.2.1 hTZ.2.2.2.1 hTB.2.2.2.1
    hcX hcZ hcXt hMX0 hMZ0 hMXt0 hcoX hcoZ hcoXt hxoff hyoff (fun _ _ => (add_zero _).symm)
    (fun k R d => (iritaniGiventalShift X.over I r hr codimension g ω
      ((masterCurveCoordinates X.over I r hr codimension g).symm
        (MasterCurveCoordinate.mk 0 0 0 k)) R).val.coeff d)
    (fun R d => (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω R).coeff d)
    (fun k R d => by
      rw [hρ, hρ, hρ, hρ]
      exact hspec k R d)

/-- The shifted words of a family of inputs are the values of linear operators. For every bulk index
set there are linear operators, one for each offset and each shift, such that the word with offset
`o` and shift `k` is the operator of `(o, k)` applied to the word with offset and shift zero. The
operators compose by adding offsets and shifts. The word with offset and shift zero has the
coefficients of the inputs themselves. In particular a linear relation between words carries over
to all offsets and shifts. -/
@[blueprint "master_shifted_fourier_word_operator"]
theorem masterShiftedFourierWord_operator
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (M : Type) :
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
    let V := L → M → LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ
    (∀ (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω) (l : L) (m : M),
      masterShiftedFourierWord X I r hr codimension g ω 0 0 R l m =
        (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R m)).coeff l) ∧
    ∃ Ψ : L → ℤ → V →ₗ[ℂ] V,
      (∀ o k o' k' v, Ψ o k (Ψ o' k' v) = Ψ (o + o') (k + k') v) ∧
      ∀ (o : L) (k : ℤ) (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω),
        masterShiftedFourierWord X I r hr codimension g ω o k R =
          Ψ o k (masterShiftedFourierWord X I r hr codimension g ω 0 0 R) := by
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  obtain ⟨hzero, Ψ, hcomp, hword⟩ := masterShift_operator X I r hr codimension g ω M
  refine ⟨fun R l m => ?_, Ψ, hcomp, fun o k R => ?_⟩
  · rw [masterShiftedFourierWord_apply, sub_zero]
    exact hzero (R m) l
  · have hw : ∀ (o : masterOrdinaryCoordinateSubgroup N₁[X.over]) (k : ℤ),
        masterShiftedFourierWord X I r hr codimension g ω o k R = fun d i =>
          (iritaniGiventalShift X.over I r hr codimension g ω
            ((masterCurveCoordinates X.over I r hr codimension g).symm
              (MasterCurveCoordinate.mk 0 0 0 k)) (R i)).val.coeff (d - o) := fun o k => by
      funext d i
      rw [masterShiftedFourierWord_apply]
    rw [hw o k, hw 0 0]
    exact hword o k R

end HodgeAtoms
