module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Etale.Field
import StacksFrontier.RingTheory.Etale.GaloisSplitting

/-!
# Splitting a finite étale algebra over a field, indexed by distinct targets

Pure algebra step of `generic_orbit`, independent of stacks: a finite étale
algebra over a field is split by a finite Galois extension, its algebra
homomorphisms into the splitting field are indexed by their distinct target
embeddings (only equality after composing with the second-projection
embedding `e2` is required, since distinct lifts may share a target), and
embeddings of a finite Galois extension into an algebraically closed field
extend prescribed embeddings of the base field.
-/

public section

open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- An embedding of the base field into an algebraically closed field,
transported along a finite Galois (hence algebraic) extension, extends to
the extension: given `τ : K → Ω` and `e : k → K`, some `σ : K → Ω` agrees
with `τ` after `e` on the base field. -/
theorem exists_ringHom_comp_algebraMap_eq {k K Ω : Type u} [Field k] [Field K]
    [Field Ω] [Algebra k K] [IsAlgClosed Ω] [Algebra.IsAlgebraic k K]
    (τ : K →+* Ω) (e : k →+* K) :
    ∃ σ : K →+* Ω, ∀ a : k, σ (algebraMap k K a) = τ (e a) := by
  letI : Algebra k Ω := (τ.comp e).toAlgebra
  refine ⟨(IsAlgClosed.lift (R := k) (S := K) (M := Ω)).toRingHom, fun a => ?_⟩
  have h := AlgHom.commutes (IsAlgClosed.lift (R := k) (S := K) (M := Ω)) a
  exact h

/-- **Splitting a finite étale algebra by a finite Galois extension, indexed
by distinct target embeddings.** Given a finite étale `k`-algebra `A` with a
second-projection embedding `e2 : k → A` and a diagonal `k`-algebra
homomorphism `δ : A → k` inverse to `e2`, there is a finite Galois extension
`K/k`, a finite index type `I` of distinct target embeddings `e i = lift i ∘ e2`
with `e i0 = algebraMap` and the diagonal lift first, and algebra
homomorphisms `lift i : A → K` realising them, such that every ring
homomorphism `χ : A → Ω` over `ψ ∘ algebraMap` (for `ψ : K → Ω`) has target
`χ ∘ e2 = ψ ∘ e i` for some `i`: exhaustiveness is required only after
composing with `e2`, since distinct lifts can share a target. -/
@[blueprint "generic_orbit_from_finite_fibre"]
theorem finiteEtaleAlgebra_splitting {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [Algebra.Etale k A] [Module.Finite k A]
    (e2 : k →+* A) (δ : A →ₐ[k] k) (hδ : ∀ a : k, δ (e2 a) = a) :
    ∃ (K : Type u) (instK : Field K) (instAlg : Algebra k K)
        (instFin : FiniteDimensional k K) (instGal : IsGalois k K)
        (I : Type u) (instI : Finite I) (i0 : I) (e : I → (k →+* K))
        (_ : Function.Injective e) (_ : e i0 = algebraMap k K)
        (lift : I → (A →ₐ[k] K)),
      (∀ i a, lift i (e2 a) = e i a) ∧
      (∀ x, lift i0 x = algebraMap k K (δ x)) ∧
      ∀ {Ω : Type u} [Field Ω] (ψ : K →+* Ω) (χ : A →+* Ω),
        (∀ a : k, χ (algebraMap k A a) = ψ (algebraMap k K a)) →
        ∃ i, ∀ a : k, χ (e2 a) = ψ (e i a) := by
  obtain ⟨K, instK, instAlgK, instFinK, instGal, hsplit⟩ :=
    Stacks.FiniteEtaleSplitting.exists_isGalois_splits k A
  classical
  letI := instK
  letI := instAlgK
  letI := instFinK
  letI := instGal
  haveI : Finite (A →ₐ[k] K) := inferInstance
  haveI : Fintype (A →ₐ[k] K) := Fintype.ofFinite _
  let t0 : A →ₐ[k] K := (Algebra.ofId k K).comp δ
  have ht0 : ∀ x : A, t0 x = algebraMap k K (δ x) := fun x => rfl
  let S : Set (k →+* K) := Set.range fun t : A →ₐ[k] K => t.toRingHom.comp e2
  have hSfin : S.Finite := Set.finite_range _
  haveI : Fintype ↥S := hSfin.fintype
  let i0 : ↥S := ⟨algebraMap k K, by
    have hmem : t0.toRingHom.comp e2 ∈ S := Set.mem_range_self t0
    have heq : t0.toRingHom.comp e2 = algebraMap k K := by
      ext a
      show t0 (e2 a) = algebraMap k K a
      rw [ht0, hδ]
    rwa [heq] at hmem⟩
  let lift : ↥S → (A →ₐ[k] K) := fun i =>
    if _h : i = i0 then t0 else Classical.choose i.2
  have hlift_def : ∀ i, lift i =
      (if _h : i = i0 then t0 else Classical.choose i.2) := fun i => rfl
  have hlift_target : ∀ (i : ↥S) (a : k), lift i (e2 a) = i.val a := by
    intro i a
    by_cases hi : i = i0
    · subst hi
      rw [hlift_def, dif_pos rfl]
      show t0 (e2 a) = algebraMap k K a
      rw [ht0, hδ]
    · rw [hlift_def, dif_neg hi]
      have h : (Classical.choose i.2).toRingHom.comp e2 = i.val :=
        Classical.choose_spec i.2
      show ((Classical.choose i.2).toRingHom.comp e2) a = i.val a
      rw [h]
  have hlift0 : ∀ x : A, lift i0 x = algebraMap k K (δ x) := by
    intro x
    rw [hlift_def, dif_pos rfl]
    exact ht0 x
  have hexh : ∀ {Ω : Type u} [Field Ω] (ψ : K →+* Ω) (χ : A →+* Ω),
      (∀ a : k, χ (algebraMap k A a) = ψ (algebraMap k K a)) →
      ∃ i : ↥S, ∀ a : k, χ (e2 a) = ψ (i.val a) := by
    intro Ω instΩ ψ χ hχ
    letI := instΩ
    letI : Algebra k Ω := (ψ.comp (algebraMap k K)).toAlgebra
    let χalg : A →ₐ[k] Ω := { χ with commutes' := fun a => hχ a }
    let ψalg : K →ₐ[k] Ω := { ψ with commutes' := fun a => rfl }
    let Φ : A ⊗[k] K →ₐ[k] Ω :=
      Algebra.TensorProduct.lift χalg ψalg (fun x y => mul_comm _ _)
    let φ : ((A →ₐ[k] K) → K) →+* Ω :=
      Φ.toRingHom.comp (Stacks.FiniteEtaleSplitting.splitEquiv hsplit).symm.toRingHom
    have hΦtmul : ∀ (a : A) (b : K), Φ (a ⊗ₜ[k] b) = χ a * ψ b := fun a b =>
      Algebra.TensorProduct.lift_tmul χalg ψalg _ a b
    have hφE : ∀ x : A ⊗[k] K,
        φ (Stacks.FiniteEtaleSplitting.splitEquiv hsplit x) = Φ x := by
      intro x
      show Φ.toRingHom
        ((Stacks.FiniteEtaleSplitting.splitEquiv hsplit).symm.toRingHom
          (Stacks.FiniteEtaleSplitting.splitEquiv hsplit x)) = Φ x
      have hxx : (Stacks.FiniteEtaleSplitting.splitEquiv hsplit).symm.toRingHom
          (Stacks.FiniteEtaleSplitting.splitEquiv hsplit x) = x :=
        AlgEquiv.symm_apply_apply _ x
      rw [hxx]
      rfl
    have hφtmul : ∀ (a : A) (b : K),
        φ ((fun σ => σ a * b) : (A →ₐ[k] K) → K) = χ a * ψ b := by
      intro a b
      have hEq : ((fun σ => σ a * b) : (A →ₐ[k] K) → K) =
          Stacks.FiniteEtaleSplitting.splitEquiv hsplit (a ⊗ₜ[k] b) := by
        rw [Stacks.FiniteEtaleSplitting.splitEquiv_apply,
          Stacks.FiniteEtaleSplitting.splitHom_tmul]
      rw [hEq, hφE, hΦtmul]
    have hφconst : ∀ c : K, φ (fun _ => c) = ψ c := by
      intro c
      have hEq : ((fun _ : A →ₐ[k] K => c)) = (fun σ => σ (1 : A) * c) := by
        funext σ
        simp
      rw [hEq, hφtmul, map_one, one_mul]
    have hsum1 : (∑ σ : A →ₐ[k] K, Pi.single σ (1 : K)) = 1 := by
      ext τ
      simp [Pi.single_apply, Finset.sum_apply]
    have hφsum : (∑ σ, φ (Pi.single σ (1 : K))) = 1 := by
      rw [← map_sum, hsum1, map_one]
    have hsingle_mul : ∀ σ : A →ₐ[k] K,
        (Pi.single σ (1 : K) : (A →ₐ[k] K) → K) * Pi.single σ (1 : K) =
          Pi.single σ (1 : K) := by
      intro σ
      ext τ
      by_cases h : τ = σ <;> simp [Pi.single_apply, Pi.mul_apply, h]
    obtain ⟨t, ht1⟩ : ∃ t : A →ₐ[k] K, φ (Pi.single t (1 : K)) = 1 := by
      by_contra hcon
      push_neg at hcon
      have hz : ∀ σ : A →ₐ[k] K, φ (Pi.single σ (1 : K)) = 0 := by
        intro σ
        by_contra hne
        apply hcon σ
        have h1 : φ (Pi.single σ (1 : K)) * φ (Pi.single σ (1 : K)) =
            φ (Pi.single σ (1 : K)) := by
          rw [← map_mul, hsingle_mul]
        have h2 : φ (Pi.single σ (1 : K)) * φ (Pi.single σ (1 : K)) =
            φ (Pi.single σ (1 : K)) * 1 := by rw [h1, mul_one]
        exact mul_left_cancel₀ hne h2
      rw [Finset.sum_eq_zero fun σ _ => hz σ] at hφsum
      exact zero_ne_one hφsum
    have hφ0 : ∀ σ : A →ₐ[k] K, σ ≠ t → φ (Pi.single σ (1 : K)) = 0 := by
      intro σ hne
      have hmul0 : (Pi.single σ (1 : K) : (A →ₐ[k] K) → K) * Pi.single t (1 : K) =
          0 := by
        ext τ
        simp only [Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hne
        · simp
        · simp
        · simp
      have hmul : φ (Pi.single σ (1 : K)) * φ (Pi.single t (1 : K)) = 0 := by
        rw [← map_mul, hmul0, map_zero]
      rw [ht1, mul_one] at hmul
      exact hmul
    have hφf : ∀ f : (A →ₐ[k] K) → K, φ f = ψ (f t) := by
      intro f
      have hf : f = ∑ σ, (fun _ => f σ) * Pi.single σ (1 : K) := by
        ext τ
        simp [Finset.sum_apply, Pi.mul_apply, Pi.single_apply]
      calc φ f = φ (∑ σ, (fun _ => f σ) * Pi.single σ (1 : K)) := congrArg φ hf
        _ = ∑ σ, φ ((fun _ => f σ) * Pi.single σ (1 : K)) := by rw [map_sum]
        _ = φ ((fun _ => f t) * Pi.single t (1 : K)) :=
          Finset.sum_eq_single t
            (fun σ _ hne => by rw [map_mul, hφconst, hφ0 σ hne, mul_zero])
            (fun hcon => absurd (Finset.mem_univ t) hcon)
        _ = ψ (f t) := by rw [map_mul, hφconst, ht1, mul_one]
    have hψt : ∀ a : A, ψ (t a) = χ a := by
      intro a
      have h1 := hφf (Stacks.FiniteEtaleSplitting.splitEquiv hsplit (a ⊗ₜ[k] (1 : K)))
      rw [hφE, hΦtmul] at h1
      have h2 : Stacks.FiniteEtaleSplitting.splitEquiv hsplit (a ⊗ₜ[k] (1 : K)) t =
          t a := by
        rw [Stacks.FiniteEtaleSplitting.splitEquiv_apply,
          Stacks.FiniteEtaleSplitting.splitHom_tmul]
        simp
      rw [h2, map_one, mul_one] at h1
      exact h1.symm
    refine ⟨⟨t.toRingHom.comp e2, Set.mem_range_self t⟩, fun a => ?_⟩
    show χ (e2 a) = ψ (t (e2 a))
    rw [hψt]
  exact ⟨K, instK, instAlgK, instFinK, instGal, ↥S, inferInstance, i0, Subtype.val,
    Subtype.val_injective, rfl, lift, hlift_target, hlift0, hexh⟩

end HodgeAtoms.Stack
