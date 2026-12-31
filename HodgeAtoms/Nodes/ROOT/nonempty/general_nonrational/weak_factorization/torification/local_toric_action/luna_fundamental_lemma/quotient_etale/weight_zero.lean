module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.MonoidAlgebra.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Coassociativity makes the coefficient of `1 ∈ M` invariant; stated after an arbitrary algebra
map `Φ`, so that no iterated tensor product has to be unfolded. -/
private theorem coaction_coefficient_invariant (K : Type u) [Field K] (M : Type u) [CommGroup M]
    (A : Type u) [CommRing A] [Algebra K A] (θ : A →ₐ[K] MonoidAlgebra K M ⊗[K] A)
    (hθ : ∀ (C : Type u) [CommRing C] [Algebra K C] (χ₁ χ₂ : M →* C) (x : A →ₐ[K] C) (a : A),
      Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M (χ₁ * χ₂)) x (θ a) =
        Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₁)
          ((Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₂) x).comp θ) (θ a))
    (c : MonoidAlgebra K M →ₗ[K] K) [DecidableEq M]
    (hc : ∀ (m : M) (k : K), c (MonoidAlgebra.single m k) = if m = 1 then k else 0)
    (B : Type u) [CommRing B] [Algebra K B] (Φ : MonoidAlgebra K M ⊗[K] A →ₐ[K] B) (a : A) :
    Φ (θ (TensorProduct.lid K A (LinearMap.rTensor A c (θ a)))) =
      Φ (1 ⊗ₜ TensorProduct.lid K A (LinearMap.rTensor A c (θ a))) := by
  let j : B →ₐ[K] MonoidAlgebra K M ⊗[K] B := Algebra.TensorProduct.includeRight
  let i : MonoidAlgebra K M →ₐ[K] MonoidAlgebra K M ⊗[K] B := Algebra.TensorProduct.includeLeft
  let iA : MonoidAlgebra K M →ₐ[K] MonoidAlgebra K M ⊗[K] A := Algebra.TensorProduct.includeLeft
  let aA : A →ₐ[K] MonoidAlgebra K M ⊗[K] A := Algebra.TensorProduct.includeRight
  let χ₁ : M →* MonoidAlgebra K M ⊗[K] B :=
    i.toRingHom.toMonoidHom.comp (MonoidAlgebra.of K M)
  let χ₂ : M →* MonoidAlgebra K M ⊗[K] B :=
    (j.comp (Φ.comp iA)).toRingHom.toMonoidHom.comp (MonoidAlgebra.of K M)
  let x : A →ₐ[K] MonoidAlgebra K M ⊗[K] B := j.comp (Φ.comp aA)
  have h1 : MonoidAlgebra.lift K _ M χ₁ = i := by
    refine MonoidAlgebra.algHom_ext (fun m => ?_) (Algebra.ext_id _ _ _)
    rw [MonoidAlgebra.lift_single, one_smul]
    rfl
  have h3 : MonoidAlgebra.lift K _ M χ₂ = j.comp (Φ.comp iA) := by
    refine MonoidAlgebra.algHom_ext (fun m => ?_) (Algebra.ext_id _ _ _)
    rw [MonoidAlgebra.lift_single, one_smul]
    rfl
  have h2 : Algebra.TensorProduct.productMap (MonoidAlgebra.lift K _ M χ₂) x = j.comp Φ := by
    rw [h3]
    apply Algebra.TensorProduct.ext'
    intro p y
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    change j (Φ (iA p)) * j (Φ (aA y)) = j (Φ (p ⊗ₜ y))
    rw [← map_mul, ← map_mul]
    congr 2
    simp [iA, aA]
  have key := hθ _ χ₁ χ₂ x a
  rw [h1, h2] at key
  have hleft : ∀ t : MonoidAlgebra K M ⊗[K] A,
      TensorProduct.lid K B (LinearMap.rTensor B c
        (Algebra.TensorProduct.productMap (MonoidAlgebra.lift K _ M (χ₁ * χ₂)) x t)) =
        Φ (1 ⊗ₜ TensorProduct.lid K A (LinearMap.rTensor A c t)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz, TensorProduct.tmul_add]
    | tmul p y =>
      induction p using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq, TensorProduct.tmul_add]
      | single m k =>
        have h4 : Algebra.TensorProduct.productMap (MonoidAlgebra.lift K _ M (χ₁ * χ₂)) x
            (MonoidAlgebra.single m k ⊗ₜ y) =
            MonoidAlgebra.single m k ⊗ₜ Φ (MonoidAlgebra.single m 1 ⊗ₜ y) := by
          rw [Algebra.TensorProduct.productMap_apply_tmul, MonoidAlgebra.lift_single]
          change k • ((MonoidAlgebra.single m (1 : K) ⊗ₜ[K] (1 : B)) *
              (1 ⊗ₜ Φ (MonoidAlgebra.single m 1 ⊗ₜ 1))) * (1 ⊗ₜ Φ (1 ⊗ₜ y)) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, smul_mul_assoc,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, one_mul, ← map_mul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.smul_tmul',
            MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h4]
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hc]
        split_ifs with hm
        · subst hm
          rw [← MonoidAlgebra.one_def, TensorProduct.tmul_smul, map_smul]
        · simp
  have hright : ∀ t : MonoidAlgebra K M ⊗[K] A,
      TensorProduct.lid K B (LinearMap.rTensor B c
        (Algebra.TensorProduct.productMap i ((j.comp Φ).comp θ) t)) =
        Φ (θ (TensorProduct.lid K A (LinearMap.rTensor A c t))) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul p y =>
      have h5 : Algebra.TensorProduct.productMap i ((j.comp Φ).comp θ) (p ⊗ₜ y) =
          p ⊗ₜ Φ (θ y) := by
        rw [Algebra.TensorProduct.productMap_apply_tmul]
        change (p ⊗ₜ[K] (1 : B)) * (1 ⊗ₜ Φ (θ y)) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h5]
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
  exact (hright (θ a)).symm.trans
    ((congrArg (fun z => TensorProduct.lid K B (LinearMap.rTensor B c z)) key).symm.trans
      (hleft (θ a)))

/-- The Reynolds operator of a coaction `θ : A → K[M] ⊗ A` of a group algebra: the coefficient of
`1 ∈ M`. It takes values in the invariants, is linear over them, and vanishes at a point `x` on the
functions which vanish on the whole orbit of `x`, provided the characters of `M` separate points. -/
theorem exists_reynolds_of_coaction (K : Type u) [Field K] (M : Type u) [CommGroup M]
    (hM : ∃ χ : M →* Kˣ, Function.Injective χ)
    (A : Type u) [CommRing A] [Algebra K A] (θ : A →ₐ[K] MonoidAlgebra K M ⊗[K] A)
    (hθ : ∀ (C : Type u) [CommRing C] [Algebra K C] (χ₁ χ₂ : M →* C) (x : A →ₐ[K] C) (a : A),
      Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M (χ₁ * χ₂)) x (θ a) =
        Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₁)
          ((Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₂) x).comp θ) (θ a)) :
    ∃ r : A →+ A, r 1 = 1 ∧ (∀ a, θ (r a) = 1 ⊗ₜ r a) ∧
      (∀ a b, θ b = 1 ⊗ₜ b → r (a * b) = r a * b) ∧
      ∀ (x : A →ₐ[K] K) (f : A),
        (∀ χ : M →* Kˣ, Algebra.TensorProduct.productMap
          (MonoidAlgebra.lift K K M ((Units.coeHom K).comp χ)) x (θ f) = 0) → x (r f) = 0 := by
  classical
  let c : MonoidAlgebra K M →ₗ[K] K :=
    Finsupp.lapply (1 : M) ∘ₗ (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
  have hc : ∀ (m : M) (k : K), c (MonoidAlgebra.single m k) = if m = 1 then k else 0 := by
    intro m k
    simp [c, Finsupp.single_apply]
  let E : ∀ (X : Type u) [CommRing X] [Algebra K X], MonoidAlgebra K M ⊗[K] X →ₗ[K] X :=
    fun X _ _ => (TensorProduct.lid K X).toLinearMap ∘ₗ LinearMap.rTensor X c
  have hE : ∀ (X : Type u) [CommRing X] [Algebra K X] (p : MonoidAlgebra K M) (y : X),
      E X (p ⊗ₜ y) = c p • y := by
    intro X _ _ p y
    simp [E]
  have hc1 : c 1 = 1 := by
    rw [MonoidAlgebra.one_def, hc, if_pos rfl]
  refine ⟨(E A ∘ₗ θ.toLinearMap).toAddMonoidHom, ?_, ?_, ?_, ?_⟩
  · change E A (θ 1) = 1
    rw [map_one, Algebra.TensorProduct.one_def, hE, hc1, one_smul]
  · intro a
    exact coaction_coefficient_invariant K M A θ hθ c hc _ (AlgHom.id K _) a
  · intro a b hb
    change E A (θ (a * b)) = E A (θ a) * b
    rw [map_mul, hb]
    generalize θ a = t
    induction t using TensorProduct.inductionOn with
    | add y z hy hz => simp only [add_mul, map_add, hy, hz]
    | tmul p y => rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hE, hE, smul_mul_assoc]
  · intro x f hf
    change x (E A (θ f)) = 0
    let P : MonoidAlgebra K M := TensorProduct.rid K (MonoidAlgebra K M)
      (LinearMap.lTensor (MonoidAlgebra K M) x.toLinearMap (θ f))
    have hP1 : ∀ t : MonoidAlgebra K M ⊗[K] A,
        c (TensorProduct.rid K (MonoidAlgebra K M)
          (LinearMap.lTensor (MonoidAlgebra K M) x.toLinearMap t)) = x (E A t) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul p y => simp [hE, mul_comm]
    have hP2 : ∀ (χ : M →* K) (t : MonoidAlgebra K M ⊗[K] A),
        MonoidAlgebra.lift K K M χ (TensorProduct.rid K (MonoidAlgebra K M)
          (LinearMap.lTensor (MonoidAlgebra K M) x.toLinearMap t)) =
          Algebra.TensorProduct.productMap (MonoidAlgebra.lift K K M χ) x t := by
      intro χ t
      induction t using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul p y => simp [mul_comm]
    have hP : P = 0 := by
      obtain ⟨χ₀, hχ₀⟩ := hM
      let ev : M → (M →* Kˣ) →* K := fun m =>
        { toFun := fun χ => (χ m : K)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hev : Function.Injective ev := by
        intro m n h
        exact hχ₀ (Units.ext (DFunLike.congr_fun h χ₀))
      have hli : LinearIndependent K fun m => (ev m : (M →* Kˣ) → K) :=
        (linearIndependent_monoidHom (M →* Kˣ) K).comp ev hev
      have hsum : Finsupp.linearCombination K (fun m => (ev m : (M →* Kˣ) → K)) P.coeff = 0 := by
        funext χ
        have h5 : MonoidAlgebra.lift K K M ((Units.coeHom K).comp χ) P = 0 :=
          (hP2 _ (θ f)).trans (hf χ)
        rw [MonoidAlgebra.lift_apply] at h5
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
        exact h5
      have h6 := linearIndependent_iff.mp hli _ hsum
      apply MonoidAlgebra.coeff_injective
      rw [h6, MonoidAlgebra.coeff_zero]
    rw [← hP1]
    change c P = 0
    rw [hP, map_zero]

end HodgeAtoms
