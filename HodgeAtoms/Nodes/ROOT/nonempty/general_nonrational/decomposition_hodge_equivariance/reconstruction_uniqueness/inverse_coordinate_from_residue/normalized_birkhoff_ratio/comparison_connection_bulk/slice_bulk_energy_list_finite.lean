module
public meta import HodgeAtoms.Blueprint.Attr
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
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.homogeneous_basis_inputs
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_phi
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_phi_e0
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.regular_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_ramified_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.positive_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.exponent_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.blowup_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.blowup_product_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.finite_bulk_derivative_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.bulk_star_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
import Mathlib.Data.Fintype.EquivFin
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

/-- For fixed total degree and bulk monomial, only finitely many curve, section and insertion list decompositions contribute when the section has finite Laurent support and the insertions have bounded Laurent support and positive energy. -/
@[blueprint "HodgeAtoms.slice_bulk_energy_list_finite"]
theorem slice_bulk_energy_list_finite
    {D Λ K : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ)
    (ρ : (Λ × (K →₀ ℕ)) →+ ℝ)
    (hρnn : ∀ l m, l ∈ Wdeg → 0 ≤ ρ (l, m))
    (hρpos : ∀ l m, l ∈ Wdeg → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m))
    (hρfin : ∀ B : ℝ, {q : Λ × (K →₀ ℕ) | q.1 ∈ Wdeg ∧ ρ q ≤ B}.Finite)
    (ex : D → Λ × ℤ)
    (hex_mem : ∀ dd, (ex dd).1 ∈ Wdeg)
    (hex_fib : ∀ x : Λ × ℤ, {dd : D | ex dd = x}.Finite)
    (Nbound : Λ → (K →₀ ℕ) → ℕ)
    (P Q : (Λ × ℤ) → (K →₀ ℕ) → Prop)
    (hP_mem : ∀ l m, P l m → l.1 ∈ Wdeg)
    (hP_k_fin : ∀ (d : Wdeg) (m : K →₀ ℕ), {k : ℤ | P (d.val, k) m}.Finite)
    (hQ_abs : ∀ l m k, Q (l, k) m →
      l ∈ Wdeg ∧ (l, m) ≠ 0 ∧ -((Nbound l m : ℕ) : ℤ) ≤ k ∧ k ≤ ((Nbound l m : ℕ) : ℤ))
    (l : Λ × ℤ) (m : K →₀ ℕ) :
    {s : D × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
      P s.2.1.1 s.2.1.2 ∧ (∀ y ∈ s.2.2, Q y.1 y.2) ∧
      (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite := by
  classical
  have hlistFin : ∀ (Sfin : Finset ((Λ × ℤ) × (K →₀ ℕ))) (len : ℕ),
      {ys : List ((Λ × ℤ) × (K →₀ ℕ)) | ys.length ≤ len ∧ ∀ y ∈ ys, y ∈ Sfin}.Finite := by
    intro Sfin len
    induction len with
    | zero =>
      refine (Set.finite_singleton ([] : List ((Λ × ℤ) × (K →₀ ℕ)))).subset fun ys hys => ?_
      exact Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hys.1))
    | succ len ih =>
      refine (Set.finite_singleton ([] : List ((Λ × ℤ) × (K →₀ ℕ))) |>.union
        (((Sfin.finite_toSet).prod ih).image fun p => p.1 :: p.2)).subset fun ys hys => ?_
      cases ys with
      | nil => exact Or.inl rfl
      | cons y ys =>
        exact Or.inr ⟨(y, ys), ⟨hys.2 y (List.mem_cons_self ..),
          ⟨Nat.le_of_succ_le_succ hys.1, fun z hz => hys.2 z (List.mem_cons_of_mem y hz)⟩⟩, rfl⟩
  let Btot : ℝ := ρ (l.1, m)
  let Fset : Finset (Λ × (K →₀ ℕ)) := (hρfin Btot).toFinset
  let Fnz : Finset (Λ × (K →₀ ℕ)) := Fset.filter (fun q => q ≠ 0)
  let M0 : ℕ := if hne : Fnz.Nonempty then
    Nat.floor (Btot / (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)) + 1 else 0
  let Yfin : Finset ((Λ × ℤ) × (K →₀ ℕ)) :=
    Fnz.biUnion fun q =>
      (Finset.Icc (-((Nbound q.1 q.2 : ℕ) : ℤ)) ((Nbound q.1 q.2 : ℕ) : ℤ)).image fun k' =>
        ((q.1, k'), q.2)
  let Pfin : Finset ((Λ × ℤ) × (K →₀ ℕ)) :=
    Fset.biUnion fun q =>
      if hq : q.1 ∈ Wdeg then
        (hP_k_fin ⟨q.1, hq⟩ q.2).toFinset.image fun k' => ((q.1, k'), q.2)
      else ∅
  have hS_sub : {s : D × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
      P s.2.1.1 s.2.1.2 ∧ (∀ y ∈ s.2.2, Q y.1 y.2) ∧
      (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m)} ⊆
      ⋃ p ∈ ((Pfin : Set ((Λ × ℤ) × (K →₀ ℕ))) ×ˢ
          {ys : List ((Λ × ℤ) × (K →₀ ℕ)) | ys.length ≤ M0 ∧ ∀ y ∈ ys, y ∈ Yfin}),
        (fun dd => (dd, p.1, p.2)) '' {dd : D | ex dd = l - p.1.1 - p.2.sum.1} := by
    rintro ⟨dd, ψ, Λ₁⟩ ⟨hψ, hΛ, hsum⟩
    have hψW : ψ.1.1 ∈ Wdeg := hP_mem ψ.1 ψ.2 hψ
    have hΛA := fun y hy => hQ_abs y.1.1 y.2 y.1.2 (hΛ y hy)
    have hsum1 : (ex dd).1 + ψ.1.1 + (Λ₁.map fun y => y.1.1).sum = l.1 := by
      have h1 := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) hsum
      have hL : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)), ys.sum.1.1 = (ys.map fun y => y.1.1).sum := by
        intro ys; induction ys with
        | nil => rfl
        | cons y ys ih => simp only [List.sum_cons, List.map_cons, Prod.fst_add, ih]
      change (ex dd).1 + ψ.1.1 + Λ₁.sum.1.1 = l.1 at h1
      rwa [hL] at h1
    have hsumM : ψ.2 + (Λ₁.map fun y => y.2).sum = m := by
      have h3 := congrArg Prod.snd hsum
      have hL : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)), ys.sum.2 = (ys.map fun y => y.2).sum := by
        intro ys; induction ys with
        | nil => rfl
        | cons y ys ih => simp only [List.sum_cons, List.map_cons, Prod.snd_add, ih]
      change (0 : K →₀ ℕ) + ψ.2 + Λ₁.sum.2 = m at h3
      rwa [zero_add, hL] at h3
    have hρ_sum : ρ ((ex dd).1, 0) + ρ (ψ.1.1, ψ.2) +
        (Λ₁.map fun y => ρ (y.1.1, y.2)).sum = Btot := by
      have hadd_p : ((ex dd).1, (0 : K →₀ ℕ)) + (ψ.1.1, ψ.2) +
          (Λ₁.map fun y => (y.1.1, y.2)).sum = (l.1, m) := by
        have hL1 : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)), (ys.map fun y => (y.1.1, y.2)).sum =
            ((ys.map fun y => y.1.1).sum, (ys.map fun y => y.2).sum) := by
          intro ys; induction ys with
          | nil => rfl
          | cons y ys ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            rfl
        rw [hL1]; exact Prod.ext hsum1 (by simpa using hsumM)
      dsimp only [Btot]; rw [← hadd_p, map_add, map_add]
      congr 1
      have hLm : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)), ρ (ys.map fun y => (y.1.1, y.2)).sum =
          (ys.map fun y => ρ (y.1.1, y.2)).sum := by
        intro ys; induction ys with
        | nil => simp
        | cons y ys ih => simp only [List.map_cons, List.sum_cons, map_add, ih]
      exact (hLm Λ₁).symm
    have hΛ_sum_nn : 0 ≤ (Λ₁.map fun y => ρ (y.1.1, y.2)).sum :=
      List.sum_nonneg fun r hr => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr; exact hρnn _ _ (hΛA y hy).1
    have hψ_F : (ψ.1.1, ψ.2) ∈ Fset := (Set.Finite.mem_toFinset _).mpr
      ⟨hψW, by have := hρnn _ 0 (hex_mem dd); linarith⟩
    have hΛ_Fnz : ∀ y ∈ Λ₁, (y.1.1, y.2) ∈ Fnz := fun y hy => Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨(hΛA y hy).1, by
        have h1 := hρnn _ 0 (hex_mem dd); have h2 := hρnn _ ψ.2 hψW
        have hle : ρ (y.1.1, y.2) ≤ (Λ₁.map fun z => ρ (z.1.1, z.2)).sum :=
          List.single_le_sum (fun r hr => by obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr; exact hρnn _ _ (hΛA z hz).1)
            _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
        linarith⟩, (hΛA y hy).2.1⟩
    have hlen : Λ₁.length ≤ M0 := by
      cases Λ₁ with
      | nil => exact Nat.zero_le _
      | cons y₀ ys₀ =>
        have hne : Fnz.Nonempty := ⟨_, hΛ_Fnz y₀ (List.mem_cons_self ..)⟩
        let ε : ℝ := (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)
        have hε_pos : 0 < ε := by
          obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp (Finset.min'_mem (Fnz.image ρ) (Finset.image_nonempty.mpr hne))
          dsimp only [ε]; rw [← hqe]
          have hqF := Finset.mem_filter.mp hq
          exact hρpos q.1 q.2 ((Set.Finite.mem_toFinset _).mp hqF.1).1
            (by by_contra h; push Not at h; exact hqF.2 (Prod.ext h.1 h.2))
        have hsum_ge : ((y₀ :: ys₀).length : ℝ) * ε ≤ ((y₀ :: ys₀).map fun y => ρ (y.1.1, y.2)).sum := by
          have haux : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)), (∀ y ∈ ys, (y.1.1, y.2) ∈ Fnz) →
              (ys.length : ℝ) * ε ≤ (ys.map fun y => ρ (y.1.1, y.2)).sum := by
            intro ys; induction ys with
            | nil => intro _; simp
            | cons y ys ih =>
              intro hall; simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
                List.map_cons, List.sum_cons]
              have h1 : ε ≤ ρ (y.1.1, y.2) :=
                Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hall y (List.mem_cons_self ..), rfl⟩)
              have h2 := ih fun z hz => hall z (List.mem_cons_of_mem y hz)
              linarith
          exact haux (y₀ :: ys₀) hΛ_Fnz
        have hle_B : ((y₀ :: ys₀).length : ℝ) * ε ≤ Btot := by
          have h1 := hρnn _ 0 (hex_mem dd); have h2 := hρnn _ ψ.2 hψW; linarith
        dsimp only [M0]; rw [dite_eq_left hne]
        exact Nat.le_succ_of_le (Nat.le_floor ((le_div_iff₀ hε_pos).mpr hle_B))
    refine Set.mem_iUnion₂.mpr ⟨(ψ, Λ₁), Set.mem_prod.mpr ⟨?_, ⟨hlen, fun y hy => ?_⟩⟩, dd, ?_, rfl⟩
    · refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(ψ.1.1, ψ.2), hψ_F, ?_⟩)
      rw [dite_eq_left hψW]
      exact Finset.mem_image.mpr ⟨ψ.1.2, (Set.Finite.mem_toFinset _).mpr hψ, rfl⟩
    · exact Finset.mem_biUnion.mpr ⟨(y.1.1, y.2), hΛ_Fnz y hy,
        Finset.mem_image.mpr ⟨y.1.2, Finset.mem_Icc.mpr ⟨(hΛA y hy).2.2.1, (hΛA y hy).2.2.2⟩, rfl⟩⟩
    · have hL := congrArg Prod.fst hsum
      change ex dd + ψ.1 + Λ₁.sum.1 = l at hL
      change ex dd = l - ψ.1 - Λ₁.sum.1
      rw [sub_right_comm, ← hL, add_sub_cancel_right, add_sub_cancel_right]
  exact (((Pfin.finite_toSet).prod (hlistFin Yfin M0)).biUnion fun p _ =>
    (hex_fib (l - p.1.1 - p.2.sum.1)).image _).subset hS_sub

end HodgeAtoms
