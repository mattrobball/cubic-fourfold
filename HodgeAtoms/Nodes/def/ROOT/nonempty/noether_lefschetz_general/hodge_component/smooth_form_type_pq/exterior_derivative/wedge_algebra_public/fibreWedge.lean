module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Alternating.Alternatization
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.Compactness.Paracompact

/-! # The wedge product of complex-valued smooth differential forms: the shuffle sum on the fibres,
finite-dimensional real normed spaces, applied pointwise to the smooth sections `A^k(M;ℂ)` of the
node `complex_valued_forms`. -/

@[expose] public section

open Bundle
open scoped Manifold ContDiff Bundle

universe u v w

/-- The wedge product of continuous alternating maps `V^k → ℂ` and `V^l → ℂ` on a finite-dimensional
real normed space `V`, as a map `V^(k+l) → ℂ`, given by the shuffle sum: its value at
`v : Fin (k + l) → V` is the sum, over the cosets `σ` of `Perm (Fin k ⊕ Fin l)` modulo
`Perm (Fin k) × Perm (Fin l)` (each has one `(k, l)`-shuffle as representative, and the summand does
not depend on the representative, as in Mathlib's `AlternatingMap.domCoprod`), of
`sign σ * a (v ∘ σ ∘ inl) * b (v ∘ σ ∘ inr)`, with `Fin k ⊕ Fin l` identified with `Fin (k + l)` by
`finSumFinEquiv`. The definition returns the family of wedge maps with this defining formula; each
`a ∧ b` is a continuous alternating real-multilinear map, as the codomain type records. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra.fibre_wedge"]
noncomputable def HodgeAtoms.fibreWedge (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    { W : ∀ {k l : ℕ}, (V [⋀^Fin k]→L[ℝ] ℂ) → (V [⋀^Fin l]→L[ℝ] ℂ) →
        (V [⋀^Fin (k + l)]→L[ℝ] ℂ) //
      ∀ (k l : ℕ) (a : V [⋀^Fin k]→L[ℝ] ℂ) (b : V [⋀^Fin l]→L[ℝ] ℂ) (v : Fin (k + l) → V),
        W a b v = ∑ σ : Equiv.Perm.ModSumCongr (Fin k) (Fin l),
          ((Equiv.Perm.sign (Quotient.out σ) : ℤ) : ℂ) *
            (a (fun i => v (finSumFinEquiv (Quotient.out σ (Sum.inl i)))) *
              b (fun j => v (finSumFinEquiv (Quotient.out σ (Sum.inr j))))) } := by
  refine ⟨fun {k l} a b => a.wedgeMul b,
    fun k l a b v => by
      classical
      change (a.wedgeMul b) v =
        ∑ σ : Equiv.Perm.ModSumCongr (Fin k) (Fin l),
          ((Equiv.Perm.sign (Quotient.out σ) : ℤ) : ℂ) *
            (a (fun i => v (finSumFinEquiv (Quotient.out σ (Sum.inl i)))) *
              b (fun j => v (finSumFinEquiv (Quotient.out σ (Sum.inr j)))))
      rw [ContinuousAlternatingMap.wedgeMul_def]
      have hpair : ContinuousAlternatingMap.pairingLinear (ContinuousLinearMap.mul ℝ ℂ) =
          LinearMap.mul' ℝ ℂ := by
        apply TensorProduct.ext'
        intro x y
        rw [ContinuousAlternatingMap.pairingLinear_tmul]
        simp
      have hP : (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
          (ContinuousLinearMap.mul ℝ ℂ).continuous₂ a b).toAlternatingMap =
          ((LinearMap.mul' ℝ ℂ).compAlternatingMap
            (a.toAlternatingMap.domCoprod b.toAlternatingMap)).domDomCongr finSumFinEquiv := by
        rw [ContinuousAlternatingMap.pairedWedge_toAlternatingMap,
          ContinuousAlternatingMap.wedgeWithUnalternated_def,
          LinearMap.compMultilinearMap_alternatization, MultilinearMap.alternatization_domDomCongr,
          MultilinearMap.domCoprod_alternatization_eq, Fintype.card_fin, Fintype.card_fin,
          AlternatingMap.domDomCongr_smul, LinearMap.compAlternatingMap_smul, hpair,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul, inv_mul_cancel₀ (by positivity),
          one_smul]
        rfl
      have hv := congrArg (fun f : V [⋀^Fin (k + l)]→ₗ[ℝ] ℂ => f v) hP
      simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at hv
      rw [hv]
      simp only [AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
        AlternatingMap.domCoprod_apply]
      rw [_root_.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      conv_lhs => rw [← Quotient.out_eq' σ]
      simp only [AlternatingMap.domCoprod.summand_mk'']
      simp
      rw [Units.smul_def, zsmul_eq_mul]⟩




