module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.translate
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier.cocycle
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import Mathlib.Tactic.Abel

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Translating the ambient coefficients of a rational series by an ordinary coordinate `y`
translates the coefficients of its pure-cocharacter Givental shift by the same `y`, at the
same shift: the three fixed-component formulas for the shift involve only shifted ambient
coefficients. -/
theorem masterFourierBlowupEquiv_word_translate (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (k : ℤ)
    (y : masterOrdinaryCoordinateSubgroup N₁[X.over])
    (F F' : localizedRationalGiventalSpace X.over I r hr codimension g ω)
    (h : ∀ d, (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω F').coeff d =
      (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω F).coeff (d - y)) :
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    ∀ d, (iritaniGiventalShift X.over I r hr codimension g ω
        ((masterCurveCoordinates X.over I r hr codimension g).symm
          (MasterCurveCoordinate.mk 0 0 0 k)) F').val.coeff d =
      (iritaniGiventalShift X.over I r hr codimension g ω
        ((masterCurveCoordinates X.over I r hr codimension g).symm
          (MasterCurveCoordinate.mk 0 0 0 k)) F).val.coeff (d - y) := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  have hspec : ∀ (t : ℤ) (f : localizedRationalGiventalSpace X.over I r hr codimension g ω)
      (d : masterOrdinaryCoordinateSubgroup N₁[X.over]),
      (masterBorelRestrictionHom X.over I g
        (((iritaniGiventalShift X.over I r hr codimension g ω
          ((masterCurveCoordinates X.over I r hr codimension g).symm
            (MasterCurveCoordinate.mk 0 0 0 t)) f).val).coeff d)).1 =
        (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit)
          t).1.1 *
          localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) t
            ((masterBorelRestrictionHom X.over I g
              ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω f).coeff
                (d - ⟨(0, ![t, 0, 0]), rfl⟩))).1) ∧
      (masterBorelRestrictionHom X.over I g
        (((iritaniGiventalShift X.over I r hr codimension g ω
          ((masterCurveCoordinates X.over I r hr codimension g).symm
            (MasterCurveCoordinate.mk 0 0 0 t)) f).val).coeff d)).2.1 =
        ((iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit)
          t).1.1 *
          (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ)))
            (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit)
            (-t)).1.1) *
          localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) t
            ((masterBorelRestrictionHom X.over I g
              ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω f).coeff
                (d - ⟨(0, ![0, t, 0]), rfl⟩))).2.1) ∧
      (masterBorelRestrictionHom X.over I g
        (((iritaniGiventalShift X.over I r hr codimension g ω
          ((masterCurveCoordinates X.over I r hr codimension g).symm
            (MasterCurveCoordinate.mk 0 0 0 t)) f).val).coeff d)).2.2 =
        (iritaniChernMultiplier (R := ↥(Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ)))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit)
          (-t)).1.1 *
          localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) t
            ((masterBorelRestrictionHom X.over I g
              ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω f).coeff
                d)).2.2) := by
    intro t f d
    have hs := ((masterPureCocharacterFixedRestrictionsSpec_def X.over I r hr codimension g ω t f _).mp
      (masterPureCocharacterFixedRestrictions X.over I r hr codimension g ω t f)).2 d
    dsimp only [] at hs
    exact hs
  have happly : ∀ v : LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ,
      masterBorelRestrictionEquiv X.over I r hr codimension g v =
        masterBorelRestrictionHom X.over I g v :=
    fun v => masterBorelRestrictionEquiv_apply X.over I r hr codimension g v
  have hinj : Function.Injective (masterBorelRestrictionHom X.over I g) := by
    intro a b hab
    apply (masterBorelRestrictionEquiv X.over I r hr codimension g).injective
    rw [happly, happly]
    exact hab
  have hab : ∀ a b c : masterOrdinaryCoordinateSubgroup N₁[X.over], a - b - c = a - c - b :=
    fun a b c => by abel
  intro d
  apply hinj
  refine Prod.ext_iff.mpr ⟨?_, Prod.ext_iff.mpr ⟨?_, ?_⟩⟩
  · rw [(hspec k F' d).1, (hspec k F (d - y)).1, h (d - ⟨(0, ![k, 0, 0]), rfl⟩), hab]
  · rw [(hspec k F' d).2.1, (hspec k F (d - y)).2.1, h (d - ⟨(0, ![0, k, 0]), rfl⟩), hab]
  · rw [(hspec k F' d).2.2, (hspec k F (d - y)).2.2, h d]

end HodgeAtoms
