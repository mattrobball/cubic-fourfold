module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Every class of the effective monoid of the lattice without cocharacter part is the ordinary
coordinate of an effective curve class. -/
theorem masterEffectiveOrdinaryCoordinate_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (e : masterOrdinaryCoordinateSubgroup N₁[X.over])
    (he : e.val ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1) :
    ∃ q, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q = e := by
  haveI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  refine ⟨(masterEffectiveEquiv X I r hr hcodim g).symm ⟨e.val, he⟩, ?_⟩
  rw [← masterEffectiveEquiv_toOrdinary]
  apply Subtype.ext
  rw [masterEffectiveToOrdinary_val, AddEquiv.apply_symm_apply]

/-- The ordinary classes `x - y` and `y` are ordinary coordinates of effective curve classes. -/
theorem masterEffectiveOrdinaryCoordinate_exists_fibre
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    (∃ q, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q =
      (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
        (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over])) ∧
    ∃ q, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q =
      (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) := by
  have hQW := BlowupCoefficientRings.blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr
    hcodim ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  have hxy : (((⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
      (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over])) :
        masterOrdinaryCoordinateSubgroup N₁[X.over]).val = (0, ![1, -1, 0]) := by
    rw [AddSubgroup.coe_sub]
    refine Prod.ext (sub_zero _) (funext fun i => ?_)
    fin_cases i <;> simp
  exact ⟨masterEffectiveOrdinaryCoordinate_exists X I r hr hcodim g _ (hxy ▸ hQW.1),
    masterEffectiveOrdinaryCoordinate_exists X I r hr hcodim g _ hQW.2⟩

/-- The ambient series of an element of the localized Givental space has no coefficient at an
ordinary class that is not the coordinate of an effective curve class. -/
theorem intoAmbientLocalizedGiventalSpace_coeff_eq_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    (f : localizedRationalGiventalSpace X.over I r hr hcodim g ω)
    (e : masterOrdinaryCoordinateSubgroup N₁[X.over])
    (he : ∀ q, e ≠ masterEffectiveOrdinaryCoordinate X I r hr hcodim g q) :
    (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g ω f).coeff e = 0 := by
  rw [intoAmbientLocalizedGiventalSpace_coeff, dif_neg]
  intro heQ
  obtain ⟨q, hq⟩ := masterEffectiveOrdinaryCoordinate_exists X I r hr hcodim g e heQ
  exact he q hq.symm

end HodgeAtoms
