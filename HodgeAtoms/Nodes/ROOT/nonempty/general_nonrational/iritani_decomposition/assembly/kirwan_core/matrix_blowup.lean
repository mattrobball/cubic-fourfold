module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.matrix_package

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_matrices
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining

public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.package_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.weight_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.loop_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Coefficients of the substituted comparison matrix on the blowup completion. -/
theorem kirwanMatrixEntry_blowup
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    {K : Type} [Fintype K] [LinearOrder K] (p : K → ZMod 2) (columnDegree : K → ℕ)
    (hp : ∀ i, p i = (columnDegree i : ZMod 2))
    {N : ℕ} (degree : Fin N → ℕ) (enum : {n : ℕ // 0 < n} ≃ Fin N ×ₗ ℕ)
    (coords : K → (Fin N ×ₗ ℕ) →₀ ℂ)
    (hcoords : ∀ i a, coords i a ≠ 0 → degree a.1 + 2 * a.2 = columnDegree i)
    (dτ : {n : ℕ // 0 < n} → ℕ) (τIndex : K ↪ {n : ℕ // 0 < n}) (hmono : StrictMono τIndex)
    (hdeg : ∀ i, dτ (τIndex i) = columnDegree i) :
      let J := Fin N ×ₗ ℕ
      let bulk (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let D := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
      let du : ℤ := if Even (r : ℤ) then -2 else -1
      let laur := blowupLaurent ℂ (r : ℤ)
      letI : CommRing laur.carrier := laur.commRing
      letI : Algebra ℂ laur.carrier := laur.algebra
      let energy := masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
      let d (n : {n : ℕ // 0 < n}) : ℕ := degree (enum n).1 + 2 * (enum n).2
      let source := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d
      let target := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ
      let data := source.2.2.2
      let dataτ := target.2.2.2
      let R := coneBulkCompletedAlgebra data
      let Rτ := coneBulkCompletedAlgebra dataτ
      let EvenIndex := {n : {n : ℕ // 0 < n} // Even (d n)}
      let OddIndex := {n : {n : ℕ // 0 < n} // Odd (d n)}
      let Bulk := (EvenIndex →₀ ℕ) × Finset OddIndex
      let exponent (ν : Bulk) : J →₀ ℕ :=
        ν.1.sum (fun n m => Finsupp.single (enum n.val) m) + ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1
      let sign (ν : Bulk) : ℤ :=
        let word := (ν.2.sort).map (fun n => enum n.val)
        bulkKoszulSign bulk word.get
      let Bulkτ := ({n : {n : ℕ // 0 < n} // Even (dτ n)} →₀ ℕ) × Finset {n : {n : ℕ // 0 < n} // Odd (dτ n)}
      let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
        laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
      let mon (n : K →₀ ℕ) : Bulkτ :=
        ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
          (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j)))
      let sourceGenerators := laurentConeBulkGenerators du laur source.1 source.2.1 source.2.2.1 d data
      let targetGenerators := laurentConeBulkGenerators du laur target.1 target.2.1 target.2.2.1 dτ dataτ
      ∀ (u : K → TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy) (v : K → Rτ) (σ : R →ₐ[ℂ] Rτ),
        (∀ i, ((u i).coeff 0).coeff 0 = 0) →
        (∀ i β n, ((u i).coeff β).coeff n ≠ 0 → (TauCeti.oddDegree p n : ZMod 2) = p i) →
        (∀ i, v i ∈ finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)) →
        (∀ i (β : D) n z k, (∀ l, Odd (dτ (τIndex l)) → n l ≤ 1) →
          coeffτ (v i) β (mon n) z k = if z = 0 then (((u i).coeff β).coeff n).coeff k else 0) →
        (∀ x, σ (laurentConeBulkScalar du laur source.1 source.2.1 source.2.2.1 d data x) =
          laurentConeBulkScalar du laur target.1 target.2.1 target.2.2.1 dτ dataτ x) →
        (∀ β : D, σ (sourceGenerators.2.2.1 β) = targetGenerators.2.2.1 β) →
        (∀ a, σ (sourceGenerators.2.2.2 a) = ∑ i : K, coords i (enum a) • v i) →
        (∀ n, ∃ m, ∀ x : R, ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x)) →
        let B : Module.Basis K R (K → R) := Pi.basisFun R K
        let L := TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))) D energy
        let cf (x : R) (β : source.1) (ν : Bulk) (z : ℕ) (k : ℤ) := laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)
        let restr (f : (J →₀ ℕ) → ℂ) (n : K →₀ ℕ) := finiteSliceRestrictionCoefficient p coords f n
        let represents (x : R) (F : L) (i : K) : Prop :=
          ∃ (row : ℕ) (c : D → (J →₀ ℕ) → ℤ → ℕ → ℂ), (row : ZMod 2) = p i ∧
            (∀ (β : D) (β₁ : source.1), β₁.val = β.val → ∀ (ν : Bulk) z k, cf x β₁ ν z k =
              sign ν • c β (exponent ν) k z) ∧
            ∀ (β : D) (n : K →₀ ℕ) (k z : ℤ), (((F.coeff β).coeff n).coeff k).coeff z =
              if 0 ≤ z then (-1 : ℂ) ^ (TauCeti.oddDegree p n * row) *
                restr (fun m => c β m k z.toNat) n else 0
        ∀ (Ψ : (K → R) ≃ₗ[R] (K → R)) (a φ : K → K → R)
          (A Φ W : Matrix K K L), (∀ j, Ψ (a j) = φ j) →
          (∀ (j i : K) (β : source.1) (ν : Bulk) (z : ℕ) (k : ℤ), cf (a j i) β ν z k ≠ 0 ∨ cf (φ j i) β ν z k ≠ 0 ∨
            cf (Ψ (B j) i) β ν z k ≠ 0 → (ν.2.card : ZMod 2) = p j + p i) →
          (∀ i j, represents (a j i) (A i j) i) → (∀ i j, represents (φ j i) (Φ i j) i) →
          IsUnit A → (∀ i j, IsLoopBulkSubstitution p energy u ((Φ * Ring.inverse A) i j) (W i j)) →
          ∀ (i j : K) (β : D) (β₂ : target.1), β₂.val = β.val → ∀ (n : K →₀ ℕ) (z : ℕ) (k : ℤ), (∀ l, Odd (dτ (τIndex l)) → n l ≤ 1) →
            laur.presentation.coefficient z k (coneBulkCoefficient dataτ β₂ (mon n) (σ (Ψ (B j) i))) =
              (-1 : ℂ) ^ (TauCeti.oddDegree p n * (p i).val) *
                ((((W i j).coeff β).coeff n).coeff k).coeff (z : ℤ) := by
  intro J bulk D du laur energy d source target data dataτ R Rτ EvenIndex OddIndex Bulk exponent
    sign Bulkτ coeffτ mon sourceGenerators targetGenerators u v σ hu hpar hvfin hv hσs hσQ hσb htr
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω
  have hcast : ∀ a b : ℕ, ((2 - (a : ℤ) - 2 * (b : ℤ) : ℤ) : ZMod 2) = ((a + 2 * b : ℕ) : ZMod 2) := by
    intro a b
    rw [← Int.cast_natCast (a + 2 * b)]
    refine (ZMod.intCast_eq_intCast_iff _ _ 2).mpr ?_
    simp only [Int.ModEq]
    push_cast
    omega
  have hodd : ∀ m : K →₀ ℕ, TauCeti.OddSquarefree p m ↔ ∀ l, Odd (dτ (τIndex l)) → m l ≤ 1 := by
    intro m
    rw [TauCeti.oddSquarefree_iff]
    refine forall_congr' fun l => ?_
    rw [hdeg l, hp l, ZMod.natCast_eq_one_iff_odd]
  have hT := (exists_blowupTargetCompletion_eq X I r hr codimension g ω d).choose_spec.choose_spec
  have hT' := (exists_blowupTargetCompletion_eq X I r hr codimension g ω dτ).choose_spec.choose_spec
  have hpc : ∀ (z : ℕ) (k : ℤ) (a : laur.carrier), laur.presentation.coefficient z k a =
      laur.2.2.2.2.1.2.2 z k a := fun _ _ _ => rfl
  have keyτ : ∀ (β : D) (β' : target.1), β'.val = β.val → β' = β := fun _ _ h => Subtype.ext h
  have hdu : du < 0 := by unfold du; split <;> decide
  have h0 := kirwanMatrixEntry_package du hdu laur D d dτ
    (Q₁ := source.1) (Q₂ := target.1) (congrArg Sigma.fst hT) (congrArg Sigma.fst hT')
    source.2.1 source.2.2.1 target.2.1 target.2.2.1 data dataτ energy hen.1 hen.2 p τIndex hmono
    (fun i => by rw [hp i, hdeg i]) enum bulk (fun n => hcast _ _) coords
    (fun i a ha => by rw [hp i, ← hcoords i a ha]; exact hcast _ _)
    (blowupLaurent_toLoopSeries_exists (r : ℤ)) u hu hpar v σ
  have a2 : ∀ i (β : D) n z k, TauCeti.OddSquarefree p n →
      laur.2.2.2.2.1.2.2 z k (coneBulkCoefficient dataτ β (mon n) (v i)) =
      if z = 0 then (((u i).coeff β).coeff n).coeff k else 0 := fun i β n z k hn =>
    (hpc _ _ _).symm.trans (hv i β n z k ((hodd n).mp hn))
  have a3 : ∀ i (β : D) (β' : target.1), β'.val = β.val → ∀ n z k, TauCeti.OddSquarefree p n →
      laur.2.2.2.2.1.2.2 z k (coneBulkCoefficient dataτ β' (mon n) (v i)) =
      if z = 0 then (((u i).coeff β).coeff n).coeff k else 0 := fun i β β' h n z k hn => by
    rw [keyτ β β' h]
    exact a2 i β n z k hn
  have h1 := h0 (by with_reducible exact a3)
  have b3 : ∀ (β : source.1) (β' : target.1), β.val = β'.val →
      σ (sourceGenerators.2.2.1 β) = targetGenerators.2.2.1 β' := fun β β' h => by
    rw [keyτ β β' h.symm]
    exact hσQ β
  have h2 := h1 (by with_reducible exact hσs) (by with_reducible exact b3)
    (by with_reducible exact hσb) (by with_reducible exact htr)
  have hh := h2 (by with_reducible exact hvfin)
  with_reducible exact hh
end HodgeAtoms
