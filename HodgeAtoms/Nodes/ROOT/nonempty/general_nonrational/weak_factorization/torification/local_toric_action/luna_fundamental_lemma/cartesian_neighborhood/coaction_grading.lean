module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp

public section

open scoped TensorProduct

namespace HodgeAtoms

universe u v

/-- Elements of `K[M] ⊗ A` are finitely supported functions `M → A`. -/
private theorem exists_monoidAlgebra_tensor_equiv (K : Type u) [Field K] (M : Type u)
    (A : Type u) [CommRing A] [Algebra K A] :
    ∃ L : MonoidAlgebra K M ⊗[K] A ≃ₗ[K] (M →₀ A), ∀ m k a,
      L (MonoidAlgebra.single m k ⊗ₜ a) = Finsupp.single m (k • a) := by
  classical
  refine ⟨(TensorProduct.congr (MonoidAlgebra.coeffLinearEquiv K) (LinearEquiv.refl K A)) ≪≫ₗ
    TensorProduct.finsuppScalarLeft K A M, fun m k a => ?_⟩
  ext i
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.finsuppScalarLeft_apply_tmul_apply]
  simp [Finsupp.single_apply, ite_smul]

/-- An element of `K[M] ⊗ A` is the sum of its coefficients. -/
private theorem eq_sum_of_tensor_equiv (K : Type u) [Field K] (M : Type u)
    (A : Type u) [CommRing A] [Algebra K A] (L : MonoidAlgebra K M ⊗[K] A ≃ₗ[K] (M →₀ A))
    (hL : ∀ m k a, L (MonoidAlgebra.single m k ⊗ₜ a) = Finsupp.single m (k • a))
    (t : MonoidAlgebra K M ⊗[K] A) :
    t = ∑ m ∈ (L t).support, MonoidAlgebra.single m 1 ⊗ₜ L t m := by
  apply L.injective
  rw [map_sum]
  simp only [hL, one_smul]
  exact (Finsupp.sum_single (L t)).symm

/-- The value of a point of `D(M) × Spec A` on an element of `K[M] ⊗ A`. -/
private theorem productMap_lift_sum {K : Type u} [Field K] {M : Type u} [CommGroup M]
    {A : Type u} [CommRing A] [Algebra K A] {C : Type u} [CommRing C] [Algebra K C]
    (χ : M →* C) (x : A →ₐ[K] C) (s : Finset M) (c : M → A) :
    Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ) x
      (∑ n ∈ s, MonoidAlgebra.single n 1 ⊗ₜ c n) = ∑ n ∈ s, χ n * x (c n) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Algebra.TensorProduct.productMap_apply_tmul, MonoidAlgebra.lift_single, one_smul]

/-- Coassociativity of a coaction, read in an arbitrary algebra `C` receiving `K[M]` and
`K[M] ⊗ A`. -/
private theorem coassoc_sum {K : Type u} [Field K] {M : Type u} [CommGroup M]
    {A : Type u} [CommRing A] [Algebra K A] (θ : A →ₐ[K] MonoidAlgebra K M ⊗[K] A)
    (hθ : ∀ (C : Type u) [CommRing C] [Algebra K C] (χ₁ χ₂ : M →* C) (x : A →ₐ[K] C) (a : A),
      Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M (χ₁ * χ₂)) x (θ a) =
        Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₁)
          ((Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₂) x).comp θ) (θ a))
    {C : Type u} [CommRing C] [Algebra K C] (i : MonoidAlgebra K M →ₐ[K] C)
    (j : MonoidAlgebra K M ⊗[K] A →ₐ[K] C) (a : A) (s : Finset M) (c : M → A)
    (hs : θ a = ∑ n ∈ s, MonoidAlgebra.single n 1 ⊗ₜ c n) :
    ∑ n ∈ s, i (MonoidAlgebra.single n 1) * j (MonoidAlgebra.single n 1 ⊗ₜ c n) =
      ∑ n ∈ s, i (MonoidAlgebra.single n 1) * j (θ (c n)) := by
  let χ₁ : M →* C := i.toRingHom.toMonoidHom.comp (MonoidAlgebra.of K M)
  let χ₂ : M →* C := (j.comp (Algebra.TensorProduct.includeLeft : MonoidAlgebra K M →ₐ[K]
    MonoidAlgebra K M ⊗[K] A)).toRingHom.toMonoidHom.comp (MonoidAlgebra.of K M)
  let x : A →ₐ[K] C := j.comp Algebra.TensorProduct.includeRight
  have h1 : ∀ n, χ₁ n = i (MonoidAlgebra.single n 1) := fun n => rfl
  have h2 : ∀ n, χ₂ n = j (MonoidAlgebra.single n 1 ⊗ₜ 1) := fun n => rfl
  have h3 : ∀ b, x b = j (1 ⊗ₜ b) := fun b => rfl
  have h4 : ∀ n b, χ₂ n * x b = j (MonoidAlgebra.single n 1 ⊗ₜ b) := by
    intro n b
    rw [h2, h3, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hp : Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₂) x = j := by
    refine Algebra.TensorProduct.ext' fun p b => ?_
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    induction p using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, add_mul, hp, hq, TensorProduct.add_tmul, map_add]
    | single n k =>
      rw [MonoidAlgebra.lift_single, smul_mul_assoc, h4, ← map_smul, TensorProduct.smul_tmul',
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have key := hθ C χ₁ χ₂ x a
  rw [hs, productMap_lift_sum, productMap_lift_sum] at key
  simpa only [MonoidHom.mul_apply, mul_assoc, h4, hp, AlgHom.comp_apply, h1] using key

/-- Coassociativity: every coefficient of a coaction is a weight vector. -/
private theorem coaction_coefficient_weight (K : Type u) [Field K] (M : Type u) [CommGroup M]
    (A : Type u) [CommRing A] [Algebra K A] (θ : A →ₐ[K] MonoidAlgebra K M ⊗[K] A)
    (hθ : ∀ (C : Type u) [CommRing C] [Algebra K C] (χ₁ χ₂ : M →* C) (x : A →ₐ[K] C) (a : A),
      Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M (χ₁ * χ₂)) x (θ a) =
        Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₁)
          ((Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₂) x).comp θ) (θ a))
    (L : MonoidAlgebra K M ⊗[K] A ≃ₗ[K] (M →₀ A))
    (hL : ∀ m k a, L (MonoidAlgebra.single m k ⊗ₜ a) = Finsupp.single m (k • a))
    (a : A) (m : M) :
    θ (L (θ a) m) = MonoidAlgebra.single m 1 ⊗ₜ L (θ a) m := by
  classical
  obtain ⟨L', hL'⟩ := exists_monoidAlgebra_tensor_equiv K M (MonoidAlgebra K M ⊗[K] A)
  obtain ⟨c, hc⟩ : ∃ c : M →₀ A, c = L (θ a) := ⟨_, rfl⟩
  have hs : θ a = ∑ n ∈ c.support, MonoidAlgebra.single n 1 ⊗ₜ c n := by
    rw [hc]
    exact eq_sum_of_tensor_equiv K M A L hL (θ a)
  have key := coassoc_sum (C := MonoidAlgebra K M ⊗[K] (MonoidAlgebra K M ⊗[K] A)) θ hθ
    (Algebra.TensorProduct.includeLeft : MonoidAlgebra K M →ₐ[K]
      MonoidAlgebra K M ⊗[K] (MonoidAlgebra K M ⊗[K] A))
    Algebra.TensorProduct.includeRight a c.support c hs
  have h1 : ∀ (n : M) (t : MonoidAlgebra K M ⊗[K] A),
      (Algebra.TensorProduct.includeLeft : MonoidAlgebra K M →ₐ[K]
        MonoidAlgebra K M ⊗[K] (MonoidAlgebra K M ⊗[K] A)) (MonoidAlgebra.single n 1) *
        Algebra.TensorProduct.includeRight t = MonoidAlgebra.single n 1 ⊗ₜ t := by
    intro n t
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have key' : ∑ n ∈ c.support, MonoidAlgebra.single n (1 : K) ⊗ₜ[K]
      (MonoidAlgebra.single n (1 : K) ⊗ₜ[K] c n) =
      ∑ n ∈ c.support, MonoidAlgebra.single n (1 : K) ⊗ₜ[K] θ (c n) :=
    ((Finset.sum_congr rfl fun n _ => (h1 n _).symm).trans key).trans
      (Finset.sum_congr rfl fun n _ => h1 n _)
  rw [← hc]
  by_cases hm : c m = 0
  · rw [hm, map_zero, TensorProduct.tmul_zero]
  · have h5 := congrArg (fun t => L' t m) key'
    simp only [map_sum, hL', one_smul, Finset.sum_apply', Finsupp.single_apply,
      Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq, hm, not_false_eq_true, ite_true] at h5
    exact h5.symm

/-- A coaction `θ : A → K[M] ⊗ A` of the group algebra of an infinite cyclic group `M` is a
`ℤ`-grading of `A`: the degree `d` part is the space of weight vectors `θ a = χᵈ ⊗ a`. The parts
are modules over any ring `A₀` mapping onto the invariants. -/
theorem exists_gradedRing_of_coaction (K : Type u) [Field K] (M : Type u) [CommGroup M]
    (e : Multiplicative ℤ ≃* M)
    (A : Type u) [CommRing A] [Algebra K A] (θ : A →ₐ[K] MonoidAlgebra K M ⊗[K] A)
    (hθ : ∀ (C : Type u) [CommRing C] [Algebra K C] (χ₁ χ₂ : M →* C) (x : A →ₐ[K] C) (a : A),
      Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M (χ₁ * χ₂)) x (θ a) =
        Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₁)
          ((Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₂) x).comp θ) (θ a))
    (hunit : ∀ a, Algebra.TensorProduct.productMap (MonoidAlgebra.lift K A M 1)
      (AlgHom.id K A) (θ a) = a)
    (A₀ : Type v) [CommRing A₀] [Algebra A₀ A]
    (hinv : ∀ r : A₀, θ (algebraMap A₀ A r) = 1 ⊗ₜ algebraMap A₀ A r) :
    ∃ (𝒜 : ℤ → Submodule A₀ A) (_ : GradedRing 𝒜), ∀ d a,
      a ∈ 𝒜 d ↔ θ a = MonoidAlgebra.single (e (Multiplicative.ofAdd d)) 1 ⊗ₜ a := by
  classical
  obtain ⟨L, hL⟩ := exists_monoidAlgebra_tensor_equiv K M A
  let 𝒜 : ℤ → Submodule A₀ A := fun d =>
    { carrier := {a | θ a = MonoidAlgebra.single (e (Multiplicative.ofAdd d)) 1 ⊗ₜ a}
      add_mem' := fun {a b} ha hb => by
        change θ (a + b) = _
        rw [map_add, show θ a = _ from ha, show θ b = _ from hb, TensorProduct.tmul_add]
      zero_mem' := by
        change θ 0 = _
        rw [map_zero, TensorProduct.tmul_zero]
      smul_mem' := fun r a ha => by
        change θ (r • a) = _
        rw [Algebra.smul_def, map_mul, hinv, show θ a = _ from ha,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul] }
  have hmem : ∀ d a,
      a ∈ 𝒜 d ↔ θ a = MonoidAlgebra.single (e (Multiplicative.ofAdd d)) 1 ⊗ₜ a :=
    fun d a => Iff.rfl
  have hgr : SetLike.GradedMonoid 𝒜 :=
    { one_mem := by
        rw [hmem, map_one, ofAdd_zero, map_one, ← MonoidAlgebra.one_def,
          Algebra.TensorProduct.one_def]
      mul_mem := fun i j a b ha hb => by
        rw [hmem] at ha hb ⊢
        rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
          one_mul, ofAdd_add, map_mul] }
  have hcoef : ∀ (x : DirectSum ℤ fun d => 𝒜 d) (d : ℤ),
      L (θ (DirectSum.coeAddMonoidHom 𝒜 x)) (e (Multiplicative.ofAdd d)) = x d := by
    intro x d
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      rw [DirectSum.coeAddMonoidHom_of, (hmem i y).mp y.2, hL, one_smul, Finsupp.single_apply,
        DirectSum.coe_of_apply]
      by_cases h : i = d
      · subst h
        simp
      · rw [ite_eq_right h,
          ite_eq_right fun h' => h (Multiplicative.ofAdd.injective (e.injective h'))]
        rfl
    | add x y hx hy =>
      rw [map_add, map_add, map_add, Finsupp.add_apply, hx, hy, DirectSum.add_apply,
        Submodule.coe_add]
  have hint : DirectSum.IsInternal 𝒜 := by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      refine DFinsupp.ext fun d => Subtype.ext ?_
      rw [← hcoef x d, hx, map_zero, map_zero]
      rfl
    · intro a
      have ha : a = ∑ m ∈ (L (θ a)).support, L (θ a) m := by
        conv_lhs => rw [← hunit a, eq_sum_of_tensor_equiv K M A L hL (θ a)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Algebra.TensorProduct.productMap_apply_tmul, MonoidAlgebra.lift_single, one_smul,
          MonoidHom.one_apply, one_mul, AlgHom.id_apply]
      have hrange : a ∈ AddMonoidHom.mrange (DirectSum.coeAddMonoidHom 𝒜) := by
        rw [ha]
        refine sum_mem fun m _ => ?_
        refine ⟨DirectSum.of (fun d => 𝒜 d) (Multiplicative.toAdd (e.symm m)) ⟨L (θ a) m, ?_⟩,
          DirectSum.coeAddMonoidHom_of _ _ _⟩
        rw [hmem, ofAdd_toAdd, MulEquiv.apply_symm_apply]
        exact coaction_coefficient_weight K M A θ hθ L hL a m
      exact hrange
  exact ⟨𝒜, { hgr, hint.chooseDecomposition with }, hmem⟩

end HodgeAtoms
