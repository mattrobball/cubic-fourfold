module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.by_curves
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.shift_extend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.translate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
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

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The Fourier images, on the base and on the blowup, of a shifted Fourier word. They are the
images of the unshifted series, translated by the offset plus `k` times the shift class. -/
@[blueprint "master_shifted_fourier_word_images"]
theorem masterShiftedFourierWord_images (ω : AmpleRealDivisorClass C[X.over,I].blowUp) {M : Type}
    (offset : masterOrdinaryCoordinateSubgroup N₁[X.over]) (k : ℤ)
    (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω)
    (bx : N₁[X.over] × (Fin 3 → ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
    (bt : N₁[X.over] × (Fin 3 → ℤ) → M → ℤ →
      OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    let F := ComplexPoint W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : lat.2.1.1 :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    let restriction := masterBorelRestrictionHom X.over I g
    let slice (d : D) (m : M) : LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (coord d)
    let v := masterShiftedFourierWord X I r hr codimension g ω offset k R
    let δ : N₁[X.over] × (Fin 3 → ℤ) := offset.val + k • (0, ![0, 0, 1])
    (FixedDivisorFourierImage (ComplexPoint X.over) (fun d : D => (coord d).val)
        (0, ![-1, 0, 1]) true 0 (masterNormalFactorX X.over)
        (fun d m => (restriction (slice d m)).1) bx →
      FixedDivisorFourierImage (ComplexPoint X.over) (fun l : L => l.val)
        (0, ![-1, 0, 1]) true 0 (masterNormalFactorX X.over)
        (fun l m => (restriction (v l m)).1) (fun l m => bx (l - δ) m)) ∧
    ∀ exceptional, FixedDivisorFourierImage (ComplexPoint Bl[X.over,I])
        (fun d : D => (coord d).val) (0, ![0, 0, 1]) false exceptional
        (masterNormalFactorXt X.over I g) (fun d m => (restriction (slice d m)).2.2) bt →
      FixedDivisorFourierImage (ComplexPoint Bl[X.over,I]) (fun l : L => l.val)
        (0, ![0, 0, 1]) false exceptional (masterNormalFactorXt X.over I g)
        (fun l m => (restriction (v l m)).2.2) (fun l m => bt (l - δ) m) := by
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
  intro F D L lat coord restriction slice v δ
  have hcurves (m : M) := masterOrdinarySeries_by_curves X I r hr codimension g ω (R m)
  have hspec (m : M) := ((masterPureCocharacterFixedRestrictionsSpec_def X.over I r hr codimension g
    ω k (R m) _).mp (masterPureCocharacterFixedRestrictions X.over I r hr codimension g ω k
      (R m))).2
  let x : L := ⟨(0, ![k, 0, 0]), rfl⟩
  have hv (l : L) (m : M) : v l m = _ :=
    masterShiftedFourierWord_apply X I r hr codimension g ω offset k R l m
  let E (l : L) (m : M) := restriction
    ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R m)).coeff l)
  have hE (d : D) (m : M) : E ⟨(coord d).val, rfl⟩ m = restriction (slice d m) :=
    congrArg restriction ((hcurves m).2.1 d)
  have hE0 (l : L) (hl : l ∉ Set.range (fun d : D => (⟨(coord d).val, rfl⟩ : L))) (m : M) :
      E l m = 0 := (congrArg restriction ((hcurves m).2.2 l hl)).trans (map_zero restriction)
  have hinj : Function.Injective (fun d : D => (⟨(coord d).val, rfl⟩ : L)) := fun d d' hd =>
    BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr codimension _ g
      (congrArg Subtype.val hd) |>
        fun h₁ => Subtype.ext ((masterBlowupCurveEquiv X.over I).injective h₁)
  have hδ : (offset + x).val + k • ((0, ![-1, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) = δ := by
    change offset.val + (0, ![k, 0, 0]) + _ = offset.val + _
    rw [add_assoc]
    refine congrArg _ (Prod.ext (zero_add _) ?_)
    funext i
    fin_cases i <;> simp
  constructor
  · exact fixedDivisorFourierImage_shift_extend (ComplexPoint X.over) _ hinj _ true (offset + x) k δ hδ
      0 (masterNormalFactorX X.over)
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit)
      _ (fun l m => (E l m).1) _ bx
      (fun c => congrArg Subtype.val
        (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit_spec)
      (fun a c => (masterNormalFactors_translate X.over I g a c).1)
      (fun d m => congrArg Prod.fst (hE d m))
      (fun l hl m => congrArg Prod.fst (hE0 l hl m))
      (fun l m => ((congrArg (fun t => (restriction t).1) (hv l m)).trans (hspec m _).1).trans
        (by rw [sub_sub]; rfl))
  · intro exceptional
    exact fixedDivisorFourierImage_shift_extend (ComplexPoint Bl[X.over,I]) _ hinj _ false offset k δ rfl
      exceptional (masterNormalFactorXt X.over I g)
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit)
      _ (fun l m => (E l m).2.2) _ bt
      (fun c => congrArg Subtype.val
        (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit_spec)
      (fun a c => (masterNormalFactors_translate X.over I g a c).2.2.2.trans
        (congrArg (masterNormalFactorXt X.over I g) (sub_eq_add_neg c a)))
      (fun d m => congrArg (fun t => t.2.2) (hE d m))
      (fun l hl m => congrArg (fun t => t.2.2) (hE0 l hl m))
      (fun l m => (congrArg (fun t => (restriction t).2.2) (hv l m)).trans (hspec m _).2.2)

end HodgeAtoms
