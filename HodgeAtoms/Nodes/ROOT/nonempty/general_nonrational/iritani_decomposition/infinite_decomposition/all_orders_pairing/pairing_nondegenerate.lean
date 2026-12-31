module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.homogeneous_sums
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
The graded extension of the Poincaré pairing to the completed ring is nondegenerate.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "H[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ

/-- The parity map fixes `1` if `1` has no entry at an odd number of odd variables. -/
theorem parity_one_eq_one
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wtM : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wtM d) (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hext : ∀ x y : coneBulkCompletedAlgebra data, (∀ β ν z k,
      coeffS z k (coneBulkCoefficient data β ν x) = coeffS z k (coneBulkCoefficient data β ν y)) →
        x = y)
    (parity : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data)
    (hp : ∀ (β : M) (ν : Idx[d]) z k x, coeffS z k (coneBulkCoefficient data β ν (parity x)) =
      (-1 : ℂ) ^ ν.2.card * coeffS z k (coneBulkCoefficient data β ν x))
    (h1 : ∀ (β : M) (ν : Idx[d]) z k, coeffS z k (coneBulkCoefficient data β ν 1) ≠ 0 →
      ((ν.2.card : ℕ) : ZMod 2) = 0) : parity 1 = 1 := by
  refine hext _ _ fun β ν z k => ?_
  rw [hp]
  by_cases h : coeffS z k (coneBulkCoefficient data β ν 1) = 0
  · rw [h, mul_zero]
  · have h2 : Even ν.2.card := (ZMod.natCast_eq_zero_iff_even).1 (h1 β ν z k h)
    rw [h2.neg_one_pow, one_mul]

open scoped Classical in
/-- A section whose graded pairing with every section is zero is zero. -/
theorem section_eq_zero_of_pairing_eq_zero
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wtM : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wtM d) (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hext : ∀ x y : coneBulkCompletedAlgebra data, (∀ β ν z k,
      coeffS z k (coneBulkCoefficient data β ν x) = coeffS z k (coneBulkCoefficient data β ν y)) →
        x = y)
    (zNeg parity : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data)
    (hz : ∀ β ν z k x, coeffS z k (coneBulkCoefficient data β ν (zNeg x)) =
      (-1 : ℂ) ^ z * coeffS z k (coneBulkCoefficient data β ν x))
    (hone : parity 1 = 1) (Y : SmoothProjectiveComplexVariety) {K : Type} [Fintype K]
    (b : K → H[Y]) (deg : K → ℕ) (hb : ∀ i, ∃ α, b i = DirectSum.of _ (deg i) α)
    (hli : LinearIndependent ℂ b) (hsp : Submodule.span ℂ (Set.range b) = ⊤)
    (f : K → coneBulkCompletedAlgebra data)
    (h0 : ∀ g : K → coneBulkCompletedAlgebra data,
      gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing Y)
        zNeg parity (∑ i, b i ⊗ₜ[ℂ] f i) (∑ i, b i ⊗ₜ[ℂ] g i) = 0) : f = 0 := by
  have h2 : ∀ j, ∑ i, ordinaryPoincarePairing Y (b i) (b j) • zNeg (f i) = 0 := by
    intro j
    have h := h0 (Pi.single j 1)
    rw [gradedPairingExtension_sum _ _ _ b deg hb] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [hone]
    · intro j' _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  funext i
  refine hext _ _ fun β ν z k => ?_
  have h3 : ∀ j, ordinaryPoincarePairing Y
      (∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • b i) (b j) = 0 := by
    intro j
    have h := congrArg (fun x => coeffS z k (coneBulkCoefficient data β ν x)) (h2 j)
    simp only [map_sum, map_smul, hz, map_zero, smul_eq_mul] at h
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero z (neg_ne_zero.2 (one_ne_zero (α := ℂ))))
    rw [Finset.mul_sum, ← h]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : ordinaryPoincarePairing Y
      (∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • b i) = 0 :=
    LinearMap.ext_on_range hsp fun j => (h3 j).trans (LinearMap.zero_apply _).symm
  have h5 := (ordinaryPoincarePairing_nondegenerate Y).1 _ fun y => by
    rw [h4]
    exact LinearMap.zero_apply y
  have h6 := Fintype.linearIndependent_iff.1 hli _ h5 i
  rw [h6, Pi.zero_apply, map_zero, map_zero]

end HodgeAtoms.BlowupCoefficientRings
