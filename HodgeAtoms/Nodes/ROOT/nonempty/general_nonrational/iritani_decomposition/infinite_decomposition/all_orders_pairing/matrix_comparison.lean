module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.scalar_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.comparison_columns
public import Mathlib.LinearAlgebra.StdBasis

/-!
The comparison of Fourier coefficients for the matrix `Φ A⁻¹`, when the columns of `A` and `Φ`
are the coefficients of the projections of completed points.
-/

public section

open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})

/-- The value of an endomorphism of a finite free module at a vector, by its columns. -/
theorem end_apply_eq_sum {R K : Type} [Ring R] [Fintype K] (B : Module.End R (K → R))
    (v : K → R) (j : K) : B v j = ∑ i, v i * B (Pi.basisFun R K i) j := by
  classical
  have h : v = ∑ i, v i • Pi.basisFun R K i := ((Pi.basisFun R K).sum_repr v).symm
  conv_lhs => rw [h]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

/-- Suppose that the columns of `A` and of `Φ` are the coefficients of the blowup projection,
after substitution, and of the projections to the base and to the center, of finitely many
completed points, and that `A` is invertible. Then the coefficient families of a homogeneous
section `f` and of `Φ A⁻¹ f` are related by the comparison of Fourier coefficients. -/
theorem laurentFourierComparison_of_matrices
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wtM : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wtM d)
    (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hS : ∀ (x y : S) (z : ℕ) (k : ℤ),
      (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y).Finite ∧
      coeffS z k (x * y) = ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y)
    (hbd : ∀ s : S, ∃ b : ℤ, ∀ a < b, ∀ z, coeffS z a s = 0)
    (hfinz : ∀ s k, {z | coeffS z k s ≠ 0}.Finite)
    {L J : Type} [AddCommMonoid L] [LinearOrder J]
    (val : M → L) (hval : Function.Injective val)
    (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, Odd (θ (e n)) ↔ Odd (d n))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ) (hsgn : ∀ ν, sgn ν =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get)
    (deg : L × ℤ → ℤ) (allowed : Set (L × ℤ)) (hallowed : ∀ l, l ∈ allowed ↔ l.1 ∈ Set.range val)
    {V Ft FX FZ : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace Ft] [TopologicalSpace FX] [TopologicalSpace FZ]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)}
    {XT : ℤ → Submodule ℂ (L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))}
    {XB : ℤ → Submodule ℂ (L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FX ℂ))}
    {ZB : ℤ → Submodule ℂ (L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FZ ℂ))} {r : ℕ}
    (maps : FourierProjectionMaps G XT XB ZB r) (substitution : L × ℤ → L × ℤ)
    {IX IZ : Type} [Fintype IX] [Fintype IZ]
    (bT : IX ⊕ (Fin (r - 1) × IZ) → OrdinaryCohomologyRing Ft ℂ)
    (bX : IX → OrdinaryCohomologyRing FX ℂ) (bZ : IZ → OrdinaryCohomologyRing FZ ℂ)
    (u : IX ⊕ (Fin (r - 1) × IZ) → ℤ)
    (t : ∀ i, (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 (u i)) (G.2.1 (u i))
      (G.2.2 (u i))).lim)
    (a : IX ⊕ (Fin (r - 1) × IZ) → L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))
    (ha : ∀ i, FourierCoefficientReindex substitution (maps.blowup (u i) (t i)).val (a i))
    (A Φ : Module.End (coneBulkCompletedAlgebra data)
      (IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data)) (hA : IsUnit A)
    (hT : ∀ i β ν z k, (a i (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν
        (A (Pi.basisFun (coneBulkCompletedAlgebra data) _ i) j)) • bT j)
    (hX : ∀ i β ν z k, ((maps.base (u i) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν
        (Φ (Pi.basisFun (coneBulkCompletedAlgebra data) _ i) (.inl j))) • bX j)
    (hZ : ∀ c i β ν z k, ((maps.center c (u i) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν
        (Φ (Pi.basisFun (coneBulkCompletedAlgebra data) _ i) (.inr (c, j)))) • bZ j)
    (hT0 : ∀ i l m, a i l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hX0 : ∀ i l m, (maps.base (u i) (t i)).val l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hZ0 : ∀ c i l m, (maps.center c (u i) (t i)).val l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (w : ℤ) (f : IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data)
    (hg : ∀ i β ν z k, coeffS z k (coneBulkCoefficient data β ν (Ring.inverse A f i)) ≠ 0 →
      deg (val β, k) + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) = w - u i)
    (vT : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))
    (vX : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FX ℂ))
    (vZ : Fin (r - 1) → L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FZ ℂ))
    (hvT : ∀ β ν z k, (vT (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (f j)) • bT j)
    (hvX : ∀ β ν z k, (vX (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν
        ((Φ * Ring.inverse A) f (.inl j))) • bX j)
    (hvZ : ∀ c β ν z k, (vZ c (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν
        ((Φ * Ring.inverse A) f (.inr (c, j)))) • bZ j)
    (hvT0 : ∀ l m, vT l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hvX0 : ∀ l m, vX l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hvZ0 : ∀ c l m, vZ c l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E) :
    LaurentFourierComparison maps substitution allowed deg θ w vT vX vZ := by
  have hAf : A (Ring.inverse A f) = f := by
    rw [← Module.End.mul_apply, Ring.mul_inverse_cancel A hA, Module.End.one_apply]
  refine laurentFourierComparison_of_columns data coeffS hS hbd hfinz val hval hvadd e θ hθ E hE
    sgn hsgn deg allowed hallowed maps substitution bT bX bZ u t a ha
    (fun i j => A (Pi.basisFun _ _ i) j) (fun i j => Φ (Pi.basisFun _ _ i) (.inl j))
    (fun c i j => Φ (Pi.basisFun _ _ i) (.inr (c, j))) hT hX hZ hT0 hX0 hZ0 w
    (Ring.inverse A f) hg vT vX vZ ?_ ?_ ?_ hvT0 hvX0 hvZ0
  · intro β ν z k
    rw [hvT]
    simp only [← end_apply_eq_sum, hAf]
  · intro β ν z k
    rw [hvX]
    simp only [← end_apply_eq_sum, Module.End.mul_apply]
  · intro c β ν z k
    rw [hvZ]
    simp only [← end_apply_eq_sum, Module.End.mul_apply]

end HodgeAtoms.BlowupCoefficientRings
