module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps.values
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import TauCeti.RingTheory.HahnSeries.Map
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.chamber_lattice_facts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.chamber_energy_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms
open BlowupCoefficientRings

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

private theorem chamber_energy_split {A : Type} [AddCommGroup A]
    (s : ℕ) (QW : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hz : ∀ l ∈ QW, l.2 2 = 0) (E : (A × (Fin 3 → ℤ)) →+ ℝ)
    (hp : ∀ m : QW, m ≠ 0 → 0 < E m.val)
    (hfin : ∀ B : ℝ, {l | l ∈ QW ∧ E l < B}.Finite)
    (hpos : 0 < E (0, ![0,1,0])) :
    let Ct := QW ⊔ AddSubmonoid.closure {(0, ![0,1,-1])} ⊔ AddSubmonoid.closure {(0, ![0,0,1])}
    ∃ e : (A × (Fin 3 → ℤ)) →+ ℝ, (∀ l ∈ Ct, l ≠ 0 → 0 < e l) ∧
      ∀ B : ℝ, {l | l ∈ Ct ∧ e l ≤ B}.Finite := by
  intro Ct
  let Λ := A × (Fin 3 → ℤ)
  let sub := blowupSubstitutionCoordinates A s
  let y : Λ := (0, ![0,1,0])
  let q : Λ := (0, ![0,1,-1])
  let z : Λ := (0, ![0,0,1])
  let e : Λ →+ ℝ :=
    { toFun := fun l => E (sub.1 l) + (l.2 2 : ℝ) * (-(E y / 2))
      map_zero' := by simp
      map_add' := by
        intro a b
        change E (sub.1 (a+b)) + ((a.2 2 + b.2 2 : ℤ) : ℝ) * _ = _
        rw [map_add, map_add, Int.cast_add, add_mul]
        exact add_add_add_comm _ _ _ _ }
  have he (l : Λ) (hl : l ∈ QW) : e l = E l := by
    have hh : sub.1 l = l := by
      rw [show sub = blowupSubstitutionCoordinates A s from rfl,
        (blowupSubstitutionCoordinates_apply _ _ _).1]
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> simp [hz l hl]
    change E (sub.1 l) + (l.2 2 : ℝ) * _ = _
    rw [hh,hz l hl]
    simp
  have hpos' : ∀ m : QW, m ≠ 0 → 0 < e m.val := by
    intro m hm
    rw [he m.val m.property]
    exact hp m hm
  have hf (B : ℝ) : {m : QW | e m.val < B}.Finite := by
    refine ((hfin B).preimage (f := fun m : QW => m.val) Subtype.val_injective.injOn).subset ?_
    intro m hm
    exact ⟨m.property, (he _ m.property) ▸ (show e m.val < B from hm)⟩
  change 0 < E y at hpos
  have hq : 0 < e q := by
    have h : sub.1 q = 0 := by
      rw [show sub = blowupSubstitutionCoordinates A s from rfl,
        (blowupSubstitutionCoordinates_apply _ _ _).1]
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> rfl
    change 0 < E (sub.1 q) + ((-1 : ℤ) : ℝ) * (-(E y / 2))
    rw [h,map_zero]
    push_cast
    linarith
  have hs : 0 < e z := by
    have h : sub.1 z = y := by
      rw [show sub = blowupSubstitutionCoordinates A s from rfl,
        (blowupSubstitutionCoordinates_apply _ _ _).1]
      rfl
    change 0 < E (sub.1 z) + ((1 : ℤ) : ℝ) * (-(E y / 2))
    rw [h]
    push_cast
    linarith
  have hqs (a b : ℕ) (hab : a • q + b • z = 0) : a = 0 ∧ b = 0 := by
    have h := congrArg e hab
    rw [map_add, map_nsmul, map_nsmul, map_zero, nsmul_eq_mul, nsmul_eq_mul] at h
    have hn := (add_eq_zero_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hq.le)
      (mul_nonneg (Nat.cast_nonneg _) hs.le)).mp h
    exact ⟨Nat.cast_eq_zero.mp ((mul_eq_zero.mp hn.1).resolve_right hq.ne'),
      Nat.cast_eq_zero.mp ((mul_eq_zero.mp hn.2).resolve_right hs.ne')⟩
  have h := chamberEnergy_pos_and_finite_of_factor (c := AddMonoidHom.id Λ) (MW := QW)
    (E := e) (fun _ => rfl) hpos' hf hq hs hqs
  rw [AddSubmonoid.map_id] at h
  refine ⟨e, h.1, fun B => (h.2 (B+1)).subset ?_⟩
  exact fun l hl => ⟨hl.1, lt_of_le_of_lt hl.2 (by linarith)⟩

/-- The chamber projects to effective degrees and admits an energy with finite sublevels. -/
@[blueprint "HodgeAtoms.exists_bulk_chamber_energy"]
theorem exists_bulk_chamber_energy
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (s : ℕ) :
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Ct := lat.2.1.2.2
    let sub := blowupSubstitutionCoordinates N₁[X.over] s
    (∀ l ∈ Ct, sub.1 l ∈ QW) ∧
      ∃ e : Λ →+ ℝ, (∀ l ∈ Ct, l ≠ 0 → 0 < e l) ∧
        ∀ B : ℝ, {l | l ∈ Ct ∧ e l ≤ B}.Finite := by
  let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let : Smooth X.over.hom := X.smooth
  let : IsProjective X.over.hom := X.projective
  intro Λ lat QW Ct sub
  have hz := fourierChamberLatticeFacts_hgQ_zero (X := X.over) I r hr codimension _ g
  refine ⟨blowupSubstitutionCoordinates_mem (Ct := Ct) (QW := QW) s hz
    (fourierChamberLatticeFacts_hy_mem (X := X.over) I r hr codimension _ g)
    (fourierChamberLatticeFacts_Ct_decomp (X := X.over) I r hr codimension _ g), ?_⟩
  obtain ⟨E,hE,_,hfin,hpos⟩ := masterEffectiveEnergy_exists_extension X.over I r hr codimension _ g ampleW
  rw [show Ct = QW ⊔ AddSubmonoid.closure {(0, ![0,1,-1])} ⊔ AddSubmonoid.closure {(0, ![0,0,1])} from fourierChamberLatticeFacts_Ct_eq (X := X.over) I r hr codimension _ g]
  refine chamber_energy_split s QW hz E ?_ hfin hpos
  intro m hm
  rw [hE m]
  exact (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW).1 m hm

end HodgeAtoms
