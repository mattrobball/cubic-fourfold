module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.by_curves
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_image_shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_map_word
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.zero
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.int_shift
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

open scoped Classical in
/-- The Fourier image, on a branch of the centre, of a shifted Fourier word. It is the image of the
unshifted series, translated by the offset plus `k` times `y`, with the Gaussian index moved by
`k (r - 1)`. The hypothesis says that the factors of the shift operator at the centre are formed
from the Chern classes of the algebraic normal bundle. -/
@[blueprint "master_shifted_fourier_word_center_image"]
theorem masterShiftedFourierWord_centerImage (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    {M : Type} (offset : masterOrdinaryCoordinateSubgroup N₁[X.over]) (k : ℤ)
    (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω)
    (hch : ∀ c : ℤ, ((masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit).1.1 =
      masterNormalFactorZNeg (ComplexPoint Z[X.over,I]) r
        (fun i => algebraicBundleChernClass (masterCenterNormalData X I r hr codimension).1.over r
          (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
          (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) c)
    (a : Fin (r - 1))
    (cz : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → M → ℤ →
      OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) :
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
    let δ : N₁[X.over] × (Fin 3 → ℤ) := offset.val + (0, ![0, k, 0])
    (∃ series : D → M →
        LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ)),
      (∀ d m, CenterInverseLambdaExpansion (ComplexPoint Z[X.over,I])
        (restriction (slice d m)).2.1 (series d m)) ∧
      ∀ (l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) m z,
        (Function.support fun d : D => if (coord d).val = l.1 then
          ((masterCenterChernGaussian X I r hr codimension a (series d m)).coeff l.2).coeff z
          else 0).Finite ∧
        cz l m z = ∑ᶠ d : D, if (coord d).val = l.1 then
          ((masterCenterChernGaussian X I r hr codimension a (series d m)).coeff l.2).coeff z
          else 0) →
    ∃ series : L → M →
        LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ)),
      (∀ l m, CenterInverseLambdaExpansion (ComplexPoint Z[X.over,I])
        (restriction (v l m)).2.1 (series l m)) ∧
      ∀ (l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) m z,
        (Function.support fun l' : L => if l'.val = l.1 then
          ((masterCenterChernGaussian X I r hr codimension a (series l' m)).coeff l.2).coeff z
          else 0).Finite ∧
        cz (l.1 - δ, l.2 - k * ((r : ℤ) - 1)) m z = ∑ᶠ l' : L, if l'.val = l.1 then
          ((masterCenterChernGaussian X I r hr codimension a (series l' m)).coeff l.2).coeff z
          else 0 := by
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
  intro F D L lat coord restriction slice v δ h
  have hcurves (m : M) := masterOrdinarySeries_by_curves X I r hr codimension g ω (R m)
  have hspec (m : M) := ((masterPureCocharacterFixedRestrictionsSpec_def X.over I r hr codimension g
    ω k (R m) _).mp (masterPureCocharacterFixedRestrictions X.over I r hr codimension g ω k
      (R m))).2
  let y : L := ⟨(0, ![0, k, 0]), rfl⟩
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
  have hcoord : Function.Injective (fun d : D => (coord d).val) := fun d d' hd =>
    hinj (Subtype.ext hd)
  refine expansionImage_shift_extend (Exp := CenterInverseLambdaExpansion (ComplexPoint Z[X.over,I]))
    (gauss := fun e p z =>
      ((masterCenterChernGaussian X I r hr codimension a e).coeff p).coeff z)
    hcoord (val := fun l : L => l.val) Subtype.val_injective
    (fun d : D => (⟨(coord d).val, rfl⟩ : L)) (fun _ => rfl)
    (centerInverseLambdaExpansion_zero _)
    (fun p z => (congrArg (fun q => (HahnSeries.coeff q p).coeff z)
      (masterCenterChernGaussian_zero X I r hr codimension a)).trans rfl)
    (fun d m => (restriction (slice d m)).2.1) (fun l m => (E l m).2.1)
    (fun d m => congrArg (fun t => t.2.1) (hE d m))
    (fun l hl m => congrArg (fun t => t.2.1) (hE0 l hl m))
    (fun y => (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology
        (ComplexPoint Z[X.over,I]) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit) k *
        iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology
        (ComplexPoint Z[X.over,I]) ℂ))
          (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit) (-k)).1.1 *
      localizedBorelTranslate (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) k y)
    (k * ((r : ℤ) - 1)) (fun y e he => ?_) _ (fun l => l - (offset + y)) δ (fun _ => rfl)
    (fun d => ⟨⟨(coord d).val, rfl⟩ + (offset + y), rfl⟩) (fun l m => ?_) cz h
  · obtain ⟨e', he', hg⟩ := masterCenterChernGaussian_intShift X I r hr codimension g _
      (fun _ => rfl) _ _ hch
      (fun c => congrArg Subtype.val (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit_spec)
      k y e he
    exact ⟨e', he', fun p z => congrArg (fun q => q.coeff z) (hg a p)⟩
  · exact ((congrArg (fun t => (restriction t).2.1) (hv l m)).trans (hspec m _).2.1).trans
      (by rw [sub_sub])

end HodgeAtoms
