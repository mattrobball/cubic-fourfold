module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.ring_transport

public section
namespace HodgeAtoms

/-- Transport a comparison and its split column expansions along a change of coefficient
ring and of basis indices. The comparison relation can constrain all three expansions. -/
theorem exists_reindexed_sourceComparison
    {R S K M I X Z L : Type} [Ring R] [Ring S] [Fintype X] [Fintype Z] [Fintype L]
    [DecidableEq X] [DecidableEq Z] [DecidableEq L] [Fintype K] [DecidableEq K]
    {T U V : Type*} [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] {P Q W : Type*}
    (e : R ≃+* S) (ι : X ⊕ (L × Z) ≃ K)
    (ix : X → K) (iz : L → Z → K)
    (hx : ∀ i, ι (.inl i) = ix i) (hz : ∀ l i, ι (.inr (l,i)) = iz l i)
    (c : M → I → ℕ → ℤ → R → ℂ) (d : M → I → ℕ → ℤ → S → ℂ)
    (he : ∀ m n z k x, d m n z k (e x) = c m n z k x)
    (b : Module.Basis K ℂ T) (u : X → U) (v : Z → V) (s : I → ℤ)
    (t : K → M → I → ℕ → ℤ → T)
    (x : K → X → M → I → ℕ → ℤ → ℂ)
    (y : K → L → Z → M → I → ℕ → ℤ → ℂ)
    (f : P → M → I → ℕ → ℤ → T) (g : Q → M → I → ℕ → ℤ → U)
    (h : W → L → M → I → ℕ → ℤ → V) (rel : K → P → Q → W → Prop)
    (ok : K → K → I → Prop)
    (A Φ : Module.End R (X ⊕ (L × Z) → R)) (ha : IsUnit A) (hp : IsUnit Φ) :
    let B := Pi.basisFun R (X ⊕ (L × Z))
    let C := Pi.basisFun S K
    (∀ j i m n z k, c m n z k (A (B j) i) =
      s n • (b.reindex ι.symm).repr (t (ι j) m n z k) i) →
    (∀ j i m n z k, c m n z k (Φ (B j) (.inl i)) = s n • x (ι j) i m n z k) →
    (∀ j l i m n z k, c m n z k (Φ (B j) (.inr (l,i))) = s n • y (ι j) l i m n z k) →
    (∀ j i m n z k, c m n z k (A (B j) i) ≠ 0 ∨ c m n z k (Φ (B j) i) ≠ 0 ∨
      c m n z k ((Φ * Ring.inverse A) (B j) i) ≠ 0 → ok (ι j) (ι i) n) →
    (∀ j, ∃ p q w,
      (∀ m n z k, f p m n z k = s n • ∑ i, c m n z k (B j i) • b.reindex ι.symm i) ∧
      (∀ m n z k, g q m n z k = s n • ∑ i, c m n z k ((Φ * Ring.inverse A) (B j) (.inl i)) • u i) ∧
      (∀ l m n z k, h w l m n z k = s n • ∑ i, c m n z k ((Φ * Ring.inverse A) (B j) (.inr (l,i))) • v i) ∧
      rel (ι j) p q w) →
    ∃ (Ψ : (K → S) ≃ₗ[S] (K → S)) (a φ : K → K → S),
      (∀ j, ∃ p q w,
        (∀ m n z k, f p m n z k = s n • ∑ i, d m n z k (C j i) • b i) ∧
        (∀ m n z k, g q m n z k = s n • ∑ i, d m n z k (Ψ (C j) (ix i)) • u i) ∧
        (∀ l m n z k, h w l m n z k = s n • ∑ i, d m n z k (Ψ (C j) (iz l i)) • v i) ∧
        rel j p q w) ∧
      (∀ j i m n z k, d m n z k (a j i) = s n • b.repr (t j m n z k) i) ∧
      (∀ j i m n z k, d m n z k (φ j (ix i)) = s n • x j i m n z k) ∧
      (∀ j l i m n z k, d m n z k (φ j (iz l i)) = s n • y j l i m n z k) ∧
      (∀ j, Ψ (a j) = φ j) ∧
      ∀ j i m n z k, d m n z k (a j i) ≠ 0 ∨ d m n z k (φ j i) ≠ 0 ∨
        d m n z k (Ψ (C j) i) ≠ 0 → ok j i n := by
  intro B C hA hX hZ hok hrel
  obtain ⟨Ψ, a, φ, hac, hφ, hΨ, hB, hout⟩ :=
    exists_transported_sourceComparison e ι c d he A Φ ha hp
  refine ⟨Ψ, a, φ, ?_, ?_, ?_, ?_, hΨ, ?_⟩
  · intro j
    obtain ⟨p, q, w, ht, hu, hv, hr⟩ := hrel (ι.symm j)
    rw [Equiv.apply_symm_apply] at hr
    refine ⟨p, q, w, ?_, ?_, ?_, hr⟩
    · intro m n z k
      rw [ht]
      refine congrArg (s n • ·) (Fintype.sum_equiv ι _ _ fun i => ?_)
      have hi := hB j (ι i) m n z k
      rw [Equiv.symm_apply_apply] at hi
      exact congrArg₂ (fun (r : ℂ) (t : T) => r • t) hi.symm (b.reindex_apply ι.symm i)
    · intro m n z k
      rw [hu]
      refine congrArg (s n • ·) (Finset.sum_congr rfl fun i _ => ?_)
      have hi := hout j (ι (.inl i)) m n z k
      rw [Equiv.symm_apply_apply] at hi
      rw [hx] at hi
      exact congrArg (· • u i) hi.symm
    · intro l m n z k
      rw [hv]
      refine congrArg (s n • ·) (Finset.sum_congr rfl fun i _ => ?_)
      have hi := hout j (ι (.inr (l,i))) m n z k
      rw [Equiv.symm_apply_apply] at hi
      rw [hz] at hi
      exact congrArg (· • v i) hi.symm
  · intro j i m n z k
    rw [hac, hA, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · intro j i m n z k
    rw [← hx, hφ, Equiv.symm_apply_apply, hX, Equiv.apply_symm_apply]
  · intro j l i m n z k
    rw [← hz, hφ, Equiv.symm_apply_apply, hZ, Equiv.apply_symm_apply]
  · intro j i m n z k hne
    rw [hac, hφ, hout] at hne
    simpa only [Equiv.apply_symm_apply] using hok (ι.symm j) (ι.symm i) m n z k hne

end HodgeAtoms
