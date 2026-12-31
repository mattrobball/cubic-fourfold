module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_laurent_bulk_coefficient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.empty_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.coordinates_of_primary

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Pos" => {a : ℕ // 0 < a}
local notation "BulkIdx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- `coordinates_of_primary` for an isomorphism `e` of algebra objects and completion data typed
as the last component of `blowupTargetCompletion`. With the isomorphism as the variable, Lean
never compares the ring structures of the two sides. -/
theorem coordinates_of_target_primary
    (Y : SmoothProjectiveComplexVariety)
    (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (r : ℕ) (hr : 2 ≤ r)
    {A0 : Type} [AddCommGroup A0]
    (QW : AddSubmonoid (A0 × (Fin 3 → ℤ)))
    (cone : Set (A0 × (Fin 3 → ℤ)))
    (wt : (A0 × (Fin 3 → ℤ)) →+ ℤ)
    (degM : QW →+ ℤ) (eQ : QW →+ ℝ)
    (hfin : ∀ B : ℝ, {b : QW | eQ b < B}.Finite)
    {J : Type} [LinearOrder J] (enum : J ≃ Pos) (db : Pos → ℕ)
    (bulkWeight : J → ℤ) :
    letI : CommRing (blowupLaurent ℂ (r : ℤ)).carrier := (blowupLaurent ℂ (r : ℤ)).commRing
    letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).carrier := (blowupLaurent ℂ (r : ℤ)).algebra
    ∀ (data : let laur := blowupLaurent ℂ (r : ℤ)
        @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
          QW inferInstance degM eQ db)
      {A : AlgCat ℂ} (e : A ≅ coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading]
      (parity : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
      (_hG : IsActualConeBulkStructure data e.toAlgEquiv grading parity F),
      let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
      let sub := blowupSubstitutionCoordinates A0 s
      let la : (A0 × (Fin 3 → ℤ)) → (A0 × (Fin 3 → ℤ)) × ℤ := fun l => (sub.1 l, sub.2 l)
      (∀ l ∈ cone, sub.1 l ∈ QW) →
      (∀ l, wt (sub.1 l) + sub.2 l * (if Even (r : ℤ) then -2 else -1) = wt l) →
      (∀ l, Even (wt l)) →
      (∀ b : QW, degM b = wt b.1) →
      (∀ a : J, bulkWeight a = 2 - (db (enum a) : ℤ)) →
      ∀ (Q : FourierChartFactors (ComplexPoint Y.over) (A0 × (Fin 3 → ℤ)) J cone wt bulkWeight),
        ∃ u : Fin (L + 1) → A,
          (∀ i, u i ∈ grading (2 - (deg i : ℤ), ((deg i : ℤ) : ZMod 2))) ∧
          (∀ i b nu j k, 0 < j →
            (blowupLaurent ℂ (r : ℤ)).presentation.coefficient j k
              (coneBulkCoefficient data b nu (e.toAlgEquiv (u i))) = 0) ∧
          (∀ i b nu k,
            (blowupLaurent ℂ (r : ℤ)).presentation.coefficient 0 k
              (coneBulkCoefficient data b nu (e.toAlgEquiv (u i))) ≠ 0 →
            ∃ (l₀ : A0 × (Fin 3 → ℤ)) (m₀ : J →₀ ℕ),
              l₀ ∈ cone ∧ (∀ a, Odd (db (enum a)) → m₀ a ≤ 1) ∧
              sub.1 l₀ = b.1 ∧ sub.2 l₀ = k ∧
              embedBulkIndex db enum.toEmbedding m₀ = nu ∧
              (deg i : ℤ) + wt l₀ + m₀.sum (fun a n => (n : ℤ) * bulkWeight a) = 2) ∧
          FourierCoefficientReindex la Q.primary (fun l m =>
            ∑ i, (if hl : l.1 ∈ QW then
              fourierLaurentBulkCoefficient (r : ℤ) enum data (e.toAlgEquiv (u i)) ⟨l.1, hl⟩ l.2 m
            else 0) •
              (DirectSum.congrLinearEquiv fun n =>
                (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv)
                ((quantumPoincareBasis Y φ).1 i)) := by
  intro data A e grading _ parity F hG
  exact coordinates_of_primary Y L φ deg hφ r hr QW cone wt degM eQ hfin enum db bulkWeight
    data e.toAlgEquiv grading parity F hG

/-- An element whose cone-bulk coefficients have the support given by
`coordinates_of_target_primary` in a degree `n` different from `0` and `2` has zero constant
coefficient, when the energy is nonnegative on the cone and positive on the class of the kernel
of the substitution. -/
theorem constantCoefficient_eq_zero_of_support
    (r : ℕ) (hr : 2 ≤ r)
    {A0 : Type} [AddCommGroup A0]
    (QW : AddSubmonoid (A0 × (Fin 3 → ℤ)))
    (cone : Set (A0 × (Fin 3 → ℤ)))
    (wt : (A0 × (Fin 3 → ℤ)) →+ ℤ) (energy : (A0 × (Fin 3 → ℤ)) →+ ℝ)
    (hq : 0 < energy (0, ![0, 1, -1])) (hwq : 0 ≤ wt (0, ![0, 1, -1]))
    (hcone : ∀ l ∈ cone, 0 ≤ energy l) (heven : ∀ l, Even (wt l))
    (degM : QW →+ ℤ) (eQ : QW →+ ℝ)
    {J : Type} [LinearOrder J] (enum : J ≃ Pos) (db : Pos → ℕ)
    (bulkWeight : J → ℤ) (n : ℕ) (hn : n ≠ 0) (hn2 : (n : ℤ) ≠ 2) :
    letI : CommRing (blowupLaurent ℂ (r : ℤ)).carrier := (blowupLaurent ℂ (r : ℤ)).commRing
    letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).carrier := (blowupLaurent ℂ (r : ℤ)).algebra
    ∀ (data : let laur := blowupLaurent ℂ (r : ℤ)
        @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
          QW inferInstance degM eQ db)
      {A : AlgCat ℂ} (e : A ≅ coneBulkCompletedAlgebra data) (x : A),
      let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
      let sub := blowupSubstitutionCoordinates A0 s
      (∀ b nu j k, 0 < j →
        (blowupLaurent ℂ (r : ℤ)).presentation.coefficient j k
          (coneBulkCoefficient data b nu (e.toAlgEquiv x)) = 0) →
      (∀ b nu k,
        (blowupLaurent ℂ (r : ℤ)).presentation.coefficient 0 k
          (coneBulkCoefficient data b nu (e.toAlgEquiv x)) ≠ 0 →
        ∃ (l₀ : A0 × (Fin 3 → ℤ)) (m₀ : J →₀ ℕ),
          l₀ ∈ cone ∧ (∀ a, Odd (db (enum a)) → m₀ a ≤ 1) ∧
          sub.1 l₀ = b.1 ∧ sub.2 l₀ = k ∧
          embedBulkIndex db enum.toEmbedding m₀ = nu ∧
          (n : ℤ) + wt l₀ + m₀.sum (fun a n => (n : ℤ) * bulkWeight a) = 2) →
      coneBulkCoefficient data 0 (0, ∅) (e.toAlgEquiv x) = 0 := by
  intro data A e x s sub hz hsupp
  apply (blowupLaurent ℂ (r : ℤ)).presentation.eq_zero_of_coefficient
  intro j k
  cases j with
  | succ j => exact hz _ _ _ k (Nat.succ_pos j)
  | zero =>
    by_contra hne
    obtain ⟨v, m, hv, hm, hv0, _, hm0, hdeg⟩ := hsupp 0 (0, ∅) k hne
    exact (blowupPrimary_empty_degree s enum db bulkWeight wt energy hq hwq v m n
      (hcone v hv) (heven v) hm hv0 hm0 hdeg).elim hn hn2

end HodgeAtoms
