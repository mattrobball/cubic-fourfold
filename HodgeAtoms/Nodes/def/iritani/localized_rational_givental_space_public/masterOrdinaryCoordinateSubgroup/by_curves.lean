module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective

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

/-- The coefficients of a rational series, extended by zero to the ordinary coordinates, are
indexed by the effective curve classes of the master blowup: the coordinate map is injective, the
extended series has the given coefficients on its image and vanishes outside. -/
@[blueprint "master_ordinary_series_by_curves"]
theorem masterOrdinarySeries_by_curves (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (f : localizedRationalGiventalSpace X.over I r hr codimension g ω) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : lat.2.1.1 :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    Function.Injective (fun d : D => (⟨(coord d).val, rfl⟩ : L)) ∧
      (∀ d : D, (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω f).coeff
        ⟨(coord d).val, rfl⟩ =
          (localizedRationalGiventalToSeries X.over I r hr codimension g ω f).coeff (coord d)) ∧
      ∀ l : L, l ∉ Set.range (fun d : D => (⟨(coord d).val, rfl⟩ : L)) →
        (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω f).coeff l = 0 := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  intro F D L lat coord
  refine ⟨fun d d' h => ?_, fun d => ?_, fun l hl => ?_⟩
  · have h₁ := BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr codimension _ g
      (congrArg Subtype.val h)
    exact Subtype.ext ((masterBlowupCurveEquiv X.over I).injective h₁)
  · exact (intoAmbientLocalizedGiventalSpace_coeff X.over I r hr codimension g ω f _).trans
      (dite_eq_left (coord d).property)
  · refine (intoAmbientLocalizedGiventalSpace_coeff X.over I r hr codimension g ω f l).trans
      (dite_eq_right fun hq => hl ?_)
    have h₂ := (equivariantCurveLattice_coordinates ℂ X.over I r hr codimension _ g).2
    obtain ⟨c, hc, hcl⟩ := h₂ ▸ hq
    refine ⟨⟨(masterBlowupCurveEquiv X.over I).symm c,
      masterBlowupCurveEquiv_symm_mem_effective X.over I hc⟩, Subtype.ext ?_⟩
    exact (congrArg lat.1.2.1 ((masterBlowupCurveEquiv X.over I).apply_symm_apply c)).trans hcl

end HodgeAtoms
