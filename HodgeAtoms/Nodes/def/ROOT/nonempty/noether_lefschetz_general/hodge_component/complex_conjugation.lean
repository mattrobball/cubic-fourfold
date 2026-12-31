module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison

/-!
# Complex conjugation on complex singular cohomology

For a space `T` whose rational singular homology is finite dimensional in every degree,
`β : ℂ ⊗[ℚ] H^k(T,ℚ) → H^k(T,ℂ)` is a `ℂ`-linear equivalence
(`finiteComparison_rationalToComplexCoefficients`).  Complex conjugation `c_k` on `H^k(T,ℂ)` is
the composite `β ∘ (conj ⊗ id) ∘ β⁻¹`, where the tensor product is the scalar-first presentation
`ℂ ⊗[ℚ] -` used by `rationalToComplexBettiCoefficients`.  The definition returns `c_k` as a
`starRingEnd ℂ`-semilinear map together with its defining relation `c_k ∘ β = β ∘ (conj ⊗ id)`,
that it fixes the image of `j`, is an involution, has as fixed points exactly the image of
`ℝ ⊗[ℚ] H^k(T,ℚ)`, is the unique additive map that fixes the image of `j` and is semilinear over
`conj`, and that the conjugate `Submodule.map c_k W` of a `ℂ`-subspace `W` is the image `c_k '' W`.
-/

@[expose] public section

open Simplicial CategoryTheory
open scoped BigOperators Simplicial TensorProduct

universe u

namespace HodgeAtoms

/-- Complex conjugation `c_k` on `H^k(T,ℂ)`, the composite `β ∘ (conj ⊗ id) ∘ β⁻¹` for the
comparison isomorphism `β` of `rationalToComplexBettiCoefficients`.  It is returned as a
`starRingEnd ℂ`-semilinear self-map `c` of `H^k(T,ℂ)` with: the defining relation
`c (β t) = β ((conj ⊗ id) t)`; `c (j y) = j y` for rational classes `y`; `c (c x) = x`;
`c x = x` exactly when `x` is in the image of `ℝ ⊗[ℚ] H^k(T,ℚ)` under `ℝ ⊆ ℂ` followed by `β`;
uniqueness among additive maps that fix every `j y` and are semilinear over `conj`; and the
conjugate subspace `Submodule.map c W` of a `ℂ`-subspace `W` has underlying set `c '' W`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation"]
noncomputable def complexConjugation (T : Type u) [TopologicalSpace T]
    (hfinite : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of T)).homology n))
    (k : ℕ) :
    let HQ : ℕ → Type u := fun n ↦ (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{u} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{u} ℚ)) n).obj (Opposite.op (TopCat.of T))
    let HC : ℕ → Type u := fun n ↦ (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{u} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{u} ℂ)) n).obj (Opposite.op (TopCat.of T))
    letI : ∀ n, Module ℚ (HC n) := fun n ↦ Module.compHom (HC n) (algebraMap ℚ ℂ)
    let data := rationalToComplexBettiCoefficients (TopCat.of T)
    let j : ∀ n, HQ n →ₗ[ℚ] HC n := fun n ↦ (data.1.2.1 n).hom
    let beta : ∀ n, (ℂ ⊗[ℚ] HQ n) →ₗ[ℂ] HC n := fun n ↦
      (j n).liftBaseChange ℂ
    let conjQ : ℂ →ₗ[ℚ] ℂ := (starRingEnd ℂ).toAddMonoidHom.toRatLinearMap
    let realQ : ℝ →ₗ[ℚ] ℂ := Complex.ofRealHom.toAddMonoidHom.toRatLinearMap
    {c : HC k →ₛₗ[starRingEnd ℂ] HC k //
      (∀ t : ℂ ⊗[ℚ] HQ k,
        c (beta k t) = beta k (TensorProduct.map conjQ LinearMap.id t)) ∧
      (∀ y : HQ k, c (j k y) = j k y) ∧
      (∀ x : HC k, c (c x) = x) ∧
      (∀ x : HC k, c x = x ↔
        x ∈ LinearMap.range
          ((beta k).restrictScalars ℚ ∘ₗ TensorProduct.map realQ LinearMap.id)) ∧
      (∀ c' : HC k →+ HC k, (∀ y : HQ k, c' (j k y) = j k y) →
        (∀ (z : ℂ) (x : HC k), c' (z • x) = starRingEnd ℂ z • c' x) → ⇑c' = ⇑c) ∧
      (∀ W : Submodule ℂ (HC k),
        ((Submodule.map c W : Submodule ℂ (HC k)) : Set (HC k)) = c '' (W : Set (HC k)))} := by
  intro HQ HC data j beta conjQ realQ
  letI : ∀ n, Module ℚ (HC n) := fun n ↦ Module.compHom (HC n) (algebraMap ℚ ℂ)
  -- The construction and its properties, for an arbitrary rational space `V` and complex space
  -- `H` with a `ℂ`-linear equivalence `e : ℂ ⊗[ℚ] V ≃ H` extending `j : V → H`.
  let main : ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] (H : Type u) [AddCommGroup H]
      [Module ℂ H] [Module ℚ H] [IsScalarTower ℚ ℂ H] (j : V →ₗ[ℚ] H)
      (beta : (ℂ ⊗[ℚ] V) →ₗ[ℂ] H) (e : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] H), (∀ t, e t = beta t) →
      (∀ (z : ℂ) (y : V), beta (z ⊗ₜ[ℚ] y) = z • j y) →
      {c : H →ₛₗ[starRingEnd ℂ] H //
        (∀ t : ℂ ⊗[ℚ] V, c (beta t) = beta (TensorProduct.map conjQ LinearMap.id t)) ∧
        (∀ y : V, c (j y) = j y) ∧
        (∀ x : H, c (c x) = x) ∧
        (∀ x : H, c x = x ↔
          x ∈ LinearMap.range
            ((beta).restrictScalars ℚ ∘ₗ TensorProduct.map realQ LinearMap.id)) ∧
        (∀ c' : H →+ H, (∀ y : V, c' (j y) = j y) →
          (∀ (z : ℂ) (x : H), c' (z • x) = starRingEnd ℂ z • c' x) → ⇑c' = ⇑c) ∧
        (∀ W : Submodule ℂ H,
          ((Submodule.map c W : Submodule ℂ H) : Set H) = c '' (W : Set H))} := by
    intro V _ _ H _ _ _ _ j beta e he hbeta
    have hsurj : Function.Surjective beta := fun x ↦ ⟨e.symm x, by rw [← he, e.apply_symm_apply]⟩
    have hinj : Function.Injective beta := fun a b h ↦ e.injective (by rw [he, he, h])
    let F : (ℂ ⊗[ℚ] V) →ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℚ] V) :=
      { toFun := TensorProduct.map conjQ LinearMap.id
        map_add' := map_add _
        map_smul' := fun z t ↦ by
          induction t with
          | tmul a y =>
            rw [TensorProduct.smul_tmul', smul_eq_mul]
            simp [conjQ, TensorProduct.smul_tmul']
          | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, smul_add] }
    have hF : ∀ (z : ℂ) (y : V), F (z ⊗ₜ[ℚ] y) = starRingEnd ℂ z ⊗ₜ[ℚ] y := fun z y ↦ by
      simp [F, conjQ]
    have hFF : ∀ t, F (F t) = t := fun t ↦ by
      induction t with
      | tmul z y => rw [hF, hF, Complex.conj_conj]
      | add s t hs ht => rw [map_add, map_add, hs, ht]
    let c : H →ₛₗ[starRingEnd ℂ] H := e.toLinearMap ∘ₛₗ (F ∘ₛₗ e.symm.toLinearMap)
    have hc : ∀ t, c (beta t) = beta (F t) := fun t ↦ by
      have h1 : c (beta t) = e (F (e.symm (beta t))) := rfl
      rw [h1, ← he t, e.symm_apply_apply, he]
    have hfix : ∀ y : V, c (j y) = j y := fun y ↦ by
      have h1 : beta ((1 : ℂ) ⊗ₜ[ℚ] y) = j y := by rw [hbeta, one_smul]
      rw [← h1, hc, hF, map_one]
    have hinv : ∀ x : H, c (c x) = x := fun x ↦ by
      obtain ⟨t, rfl⟩ := hsurj x
      rw [hc, hc, hFF]
    have hrealF : ∀ s : ℝ ⊗[ℚ] V,
        F (TensorProduct.map realQ LinearMap.id s) = TensorProduct.map realQ LinearMap.id s := by
      intro s
      induction s with
      | tmul r y =>
        rw [TensorProduct.map_tmul, hF]
        simp [realQ]
      | add s t hs ht => rw [map_add, map_add, hs, ht]
    have hhalf : ∀ u : ℂ ⊗[ℚ] V, (2⁻¹ : ℚ) • (u + F u) ∈
        LinearMap.range (TensorProduct.map realQ (LinearMap.id : V →ₗ[ℚ] V)) := by
      intro u
      induction u with
      | tmul z y =>
        refine ⟨(z.re) ⊗ₜ[ℚ] y, ?_⟩
        rw [hF, ← TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.map_tmul]
        congr 1
        apply Complex.ext <;> simp [realQ, Rat.smul_def]
        ring
      | add s t hs ht =>
        have : (2⁻¹ : ℚ) • ((s + t) + F (s + t)) =
            (2⁻¹ : ℚ) • (s + F s) + (2⁻¹ : ℚ) • (t + F t) := by
          rw [map_add, add_add_add_comm, smul_add]
        rw [this]
        exact Submodule.add_mem _ hs ht
    have hreal : ∀ x : H, c x = x ↔ x ∈ LinearMap.range
        ((beta).restrictScalars ℚ ∘ₗ TensorProduct.map realQ LinearMap.id) := by
      intro x
      constructor
      · intro hx
        obtain ⟨t, rfl⟩ := hsurj x
        have hFt : F t = t := hinj (by rw [← hc, hx])
        have h := hhalf t
        rw [hFt, ← two_smul ℚ t, smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul] at h
        obtain ⟨s, hs⟩ := h
        exact ⟨s, by simp [hs]⟩
      · rintro ⟨s, rfl⟩
        show c (beta (TensorProduct.map realQ LinearMap.id s)) =
          beta (TensorProduct.map realQ LinearMap.id s)
        rw [hc, hrealF]
    have huniq : ∀ c' : H →+ H, (∀ y : V, c' (j y) = j y) →
        (∀ (z : ℂ) (x : H), c' (z • x) = starRingEnd ℂ z • c' x) → ⇑c' = ⇑c := by
      intro c' h1 h2
      have key : ∀ t : ℂ ⊗[ℚ] V, c' (beta t) = beta (F t) := by
        intro t
        induction t with
        | tmul z y => rw [hbeta, h2, h1, hF, hbeta]
        | add s t hs ht => simp only [map_add, hs, ht]
      funext x
      obtain ⟨t, rfl⟩ := hsurj x
      rw [key, hc]
    exact ⟨c, hc, hfix, hinv, hreal, huniq, fun W ↦ Submodule.map_coe c W⟩
  have hcomp : ∃ e : (ℂ ⊗[ℚ] HQ k) ≃ₗ[ℂ] HC k, e.toLinearMap = beta k :=
    (finiteComparison_rationalToComplexCoefficients T hfinite k).1
  exact main (HQ k) (HC k) (j k) (beta k) (Classical.choose hcomp)
    (fun t ↦ LinearMap.congr_fun (Classical.choose_spec hcomp) t)
    (fun z y ↦ by change (j k).liftBaseChange ℂ (z ⊗ₜ[ℚ] y) = _; rw [LinearMap.liftBaseChange_tmul])

end HodgeAtoms
