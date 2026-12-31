module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import StacksFrontier.RingTheory.Flat.CotangentBaseChange

/-!
# Associated graded rings and flat base change

For a flat `A`-algebra `S` and an ideal `I` of `A`, the ring map
`gr_I A ⊗[A ⧸ I] (S ⧸ I S) → gr_{I S} S` is bijective.
-/

public section

open TensorProduct

universe u

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]

/-- **Associated graded rings commute with flat base change.** Let `S` be a flat `A`-algebra,
`I` an ideal of `A`, `J = I S`, and let `D = S ⧸ J` carry the `A ⧸ I`-algebra structure induced by
`A → S`. A ring map `Φ : gr_I A ⊗[A ⧸ I] D → gr_J S` which is the graded map on `gr_I A` and the
degree-zero inclusion on `D` is bijective. -/
theorem flat_associatedGraded_bijective [Module.Flat A S] (I : Ideal A) (J : Ideal S)
    (hJ : J = I.map (algebraMap A S)) (hIJ : I ≤ J.comap (algebraMap A S))
    [Algebra (A ⧸ I) (S ⧸ J)] [IsScalarTower A (A ⧸ I) (S ⧸ J)]
    (Φ : I.AssociatedGraded ⊗[A ⧸ I] (S ⧸ J) →+* J.AssociatedGraded)
    (hΦ₁ : ∀ x : I.AssociatedGraded,
      Φ (x ⊗ₜ 1) = Ideal.AssociatedGraded.map (algebraMap A S) hIJ x)
    (hΦ₂ : ∀ d : S ⧸ J, Φ (1 ⊗ₜ d) = algebraMap (S ⧸ J) J.AssociatedGraded d) :
    Function.Bijective Φ := by
  classical
  have hΦ : ∀ (x : I.AssociatedGraded) (c : S),
      Φ (x ⊗ₜ Ideal.Quotient.mk J c) =
        Ideal.AssociatedGraded.map (algebraMap A S) hIJ x * algebraMap S J.AssociatedGraded c := by
    intro x c
    have : (x ⊗ₜ[A ⧸ I] Ideal.Quotient.mk J c) = (x ⊗ₜ 1) * (1 ⊗ₜ Ideal.Quotient.mk J c) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [this, map_mul, hΦ₁, hΦ₂, Ideal.AssociatedGraded.algebraMap_quotient_mk]
  have hpow : ∀ n : ℕ, J ^ n = (I ^ n).map (algebraMap A S) := fun n => by
    rw [hJ, Ideal.map_pow]
  have hmap : ∀ (n : ℕ) (a : ↥(I ^ n)), algebraMap A S a ∈ J ^ n := fun n a => by
    rw [hpow]
    exact Ideal.mem_map_of_mem _ a.property
  -- The degreewise inverse `J ^ n ≃ (I ^ n) ⊗ S → gr_I A ⊗ D`.
  let ℓ : (n : ℕ) → ↥(I ^ n) ⊗[A] S →ₗ[A] I.AssociatedGraded ⊗[A ⧸ I] (S ⧸ J) := fun n =>
    TensorProduct.lift
      (LinearMap.mk₂ A (fun (a : ↥(I ^ n)) (c : S) =>
          Ideal.AssociatedGraded.mk I n a ⊗ₜ[A ⧸ I] Ideal.Quotient.mk J c)
        (fun a a' c => by rw [map_add, add_tmul])
        (fun r a c => by rw [LinearMap.map_smul, smul_tmul'])
        (fun a c c' => by rw [map_add, tmul_add])
        (fun r a c => by
          rw [show (Ideal.Quotient.mk J (r • c) : S ⧸ J) = r • Ideal.Quotient.mk J c from rfl,
            ← algebraMap_smul (A ⧸ I) r (Ideal.Quotient.mk J c), tmul_smul,
            algebraMap_smul]))
  have hℓ : ∀ (n : ℕ) (a : ↥(I ^ n)) (c : S),
      ℓ n (a ⊗ₜ c) = Ideal.AssociatedGraded.mk I n a ⊗ₜ Ideal.Quotient.mk J c := fun _ _ _ => rfl
  let e : (n : ℕ) → ↥(I ^ n) ⊗[A] S ≃ₗ[A] ↥((I ^ n).map (algebraMap A S)) := fun n =>
    Stacks.Ideal.tensorEquivMap (I ^ n) S
  have he : ∀ (n : ℕ) (a : ↥(I ^ n)) (c : S),
      ((e n (a ⊗ₜ c) : ↥((I ^ n).map (algebraMap A S))) : S) = c * algebraMap A S a := by
    intro n a c
    simp only [e, Stacks.Ideal.coe_tensorEquivMap_apply, Stacks.Ideal.tensorSMulHom_tmul]
    rw [Algebra.smul_def, mul_comm]
  let σ : (n : ℕ) → ↥(J ^ n) →+ I.AssociatedGraded ⊗[A ⧸ I] (S ⧸ J) := fun n =>
    { toFun := fun y => ℓ n ((e n).symm ⟨(y : S), by rw [← hpow]; exact y.property⟩)
      map_zero' := by
        have h0 : (⟨((0 : ↥(J ^ n)) : S), by rw [← hpow]; exact zero_mem _⟩ :
            ↥((I ^ n).map (algebraMap A S))) = 0 := rfl
        rw [h0, map_zero, map_zero]
      map_add' := fun y y' => by
        rw [← map_add, ← map_add]
        rfl }
  have hσ : ∀ (n : ℕ) (y : ↥(J ^ n)) (t : ↥(I ^ n) ⊗[A] S), ((e n t : _) : S) = (y : S) →
      σ n y = ℓ n t := by
    intro n y t ht
    have : (⟨(y : S), by rw [← hpow]; exact y.property⟩ :
        ↥((I ^ n).map (algebraMap A S))) = e n t := Subtype.ext ht.symm
    show ℓ n ((e n).symm _) = ℓ n t
    rw [this, LinearEquiv.symm_apply_apply]
  -- `σ n` vanishes on `J ^ (n + 1)`.
  have hσ0 : ∀ (n : ℕ) (y : ↥(J ^ n)), (y : S) ∈ J ^ (n + 1) → σ n y = 0 := by
    intro n y hy
    have hle : I ^ (n + 1) ≤ I ^ n := Ideal.pow_le_pow_right (Nat.le_succ n)
    have key : ∀ z ∈ (I ^ (n + 1)).map (algebraMap A S),
        ∃ t : ↥(I ^ n) ⊗[A] S, ((e n t : _) : S) = z ∧ ℓ n t = 0 := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ =>
        ∃ t : ↥(I ^ n) ⊗[A] S, ((e n t : _) : S) = z ∧ ℓ n t = 0) ?_ ?_ ?_ ?_
        (show z ∈ Submodule.span S (algebraMap A S '' ((I ^ (n + 1) : Ideal A) : Set A)) from hz)
      · rintro _ ⟨a, ha, rfl⟩
        refine ⟨⟨a, hle ha⟩ ⊗ₜ 1, by rw [he, one_mul], ?_⟩
        rw [hℓ, (Ideal.AssociatedGraded.mk_eq_zero_iff _).mpr ha, zero_tmul]
      · exact ⟨0, by simp, map_zero _⟩
      · rintro z₁ z₂ _ _ ⟨t₁, h₁, k₁⟩ ⟨t₂, h₂, k₂⟩
        exact ⟨t₁ + t₂, by rw [map_add, Submodule.coe_add, h₁, h₂],
          by rw [map_add, k₁, k₂, add_zero]⟩
      · rintro c z _ ⟨t, h, k⟩
        clear hz
        induction t using TensorProduct.induction_on generalizing z with
        | zero =>
          rw [map_zero, ZeroMemClass.coe_zero] at h
          exact ⟨0, by rw [← h, smul_zero, map_zero, ZeroMemClass.coe_zero], map_zero _⟩
        | tmul a s =>
          refine ⟨a ⊗ₜ (c * s), by rw [he, ← h, he, smul_eq_mul, mul_assoc], ?_⟩
          rw [hℓ] at k ⊢
          rw [map_mul]
          have : (Ideal.AssociatedGraded.mk I n a ⊗ₜ[A ⧸ I]
                (Ideal.Quotient.mk J c * Ideal.Quotient.mk J s)) =
              (1 ⊗ₜ Ideal.Quotient.mk J c) *
                (Ideal.AssociatedGraded.mk I n a ⊗ₜ Ideal.Quotient.mk J s) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [this, k, mul_zero]
        | add t₁ t₂ ih₁ ih₂ =>
          -- Scalar multiplication by `c` on the second factor preserves the kernel of `ℓ n`.
          let μ : ↥(I ^ n) ⊗[A] S →ₗ[A] ↥(I ^ n) ⊗[A] S :=
            LinearMap.lTensor _ (LinearMap.mulLeft A c)
          have hμe : ∀ t : ↥(I ^ n) ⊗[A] S, ((e n (μ t) : _) : S) = c * (e n t : S) := by
            intro t
            induction t using TensorProduct.induction_on with
            | zero => simp
            | tmul a s =>
              simp only [μ, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, he, mul_assoc]
            | add a b ha hb => simp only [map_add, Submodule.coe_add, ha, hb, mul_add]
          have hμℓ : ∀ t : ↥(I ^ n) ⊗[A] S,
              ℓ n (μ t) = (1 ⊗ₜ Ideal.Quotient.mk J c) * ℓ n t := by
            intro t
            induction t using TensorProduct.induction_on with
            | zero => simp
            | tmul a s =>
              simp only [μ, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, hℓ, map_mul,
                Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            | add a b ha hb => simp only [map_add, ha, hb, mul_add]
          exact ⟨μ (t₁ + t₂), by rw [hμe, h, smul_eq_mul], by rw [hμℓ, k, mul_zero]⟩
    obtain ⟨t, ht, ht0⟩ := key (y : S) (by rw [← hpow]; exact hy)
    rw [hσ n y t ht, ht0]
  -- Assemble the inverse on the direct sum.
  let τ : (n : ℕ) → J.GradedPiece n →+ I.AssociatedGraded ⊗[A ⧸ I] (S ⧸ J) := fun n =>
    QuotientAddGroup.lift _ (σ n) (fun y hy => by
      rw [AddMonoidHom.mem_ker]
      exact hσ0 n y hy)
  let Ψ : J.AssociatedGraded →+ I.AssociatedGraded ⊗[A ⧸ I] (S ⧸ J) := DirectSum.toAddMonoid τ
  have hΨ : ∀ (n : ℕ) (y : ↥(J ^ n)), Ψ (Ideal.AssociatedGraded.mk J n y) = σ n y := by
    intro n y
    rw [Ideal.AssociatedGraded.mk_apply]
    exact DirectSum.toAddMonoid_of τ n _
  have hleft : ∀ z, Ψ (Φ z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x d =>
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective d
      induction x using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
      | of n g =>
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ g
        rw [← Ideal.AssociatedGraded.mk_apply, hΦ, Ideal.AssociatedGraded.map_mk]
        have hc : c * algebraMap A S a ∈ J ^ n := Ideal.mul_mem_left _ _ (hmap n a)
        have hprod : Ideal.AssociatedGraded.mk J n ⟨algebraMap A S a, hmap n a⟩ *
              algebraMap S J.AssociatedGraded c =
            Ideal.AssociatedGraded.mk J n ⟨c * algebraMap A S a, hc⟩ := by
          exact (Algebra.commutes c _).symm.trans ((Algebra.smul_def c _).symm.trans
            (LinearMap.map_smul (Ideal.AssociatedGraded.mk J n) c _).symm)
        rw [hprod, hΨ, hσ n ⟨c * algebraMap A S a, hc⟩ (a ⊗ₜ c) (he n a c), hℓ]
  refine ⟨Function.LeftInverse.injective hleft, fun y => ?_⟩
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨x', hx'⟩ := hb
    exact ⟨x + x', by rw [map_add, hx, hx']⟩
  | of n g =>
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    rw [← Ideal.AssociatedGraded.mk_apply]
    obtain ⟨t, ht⟩ : ∃ t : ↥(I ^ n) ⊗[A] S, ((e n t : _) : S) = (y : S) := by
      refine ⟨(e n).symm ⟨(y : S), by rw [← hpow]; exact y.property⟩, ?_⟩
      rw [LinearEquiv.apply_symm_apply]
    have key : ∀ t : ↥(I ^ n) ⊗[A] S, ∀ y : ↥(J ^ n), ((e n t : _) : S) = (y : S) →
        ∃ x, Φ x = Ideal.AssociatedGraded.mk J n y := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero =>
        intro y hy
        rw [map_zero, ZeroMemClass.coe_zero] at hy
        refine ⟨0, ?_⟩
        rw [show y = 0 from Subtype.ext hy.symm, map_zero, map_zero]
      | tmul a c =>
        intro y hy
        rw [he] at hy
        refine ⟨Ideal.AssociatedGraded.mk I n a ⊗ₜ Ideal.Quotient.mk J c, ?_⟩
        rw [hΦ, Ideal.AssociatedGraded.map_mk]
        exact (Algebra.commutes c _).symm.trans ((Algebra.smul_def c _).symm.trans
          ((LinearMap.map_smul (Ideal.AssociatedGraded.mk J n) c _).symm.trans
            (congrArg _ (Subtype.ext hy))))
      | add a b ha hb =>
        intro y hy
        have hmem : ∀ t : ↥(I ^ n) ⊗[A] S, ((e n t : _) : S) ∈ J ^ n := fun t => by
          rw [hpow]
          exact (e n t).property
        obtain ⟨x, hx⟩ := ha ⟨_, hmem a⟩ rfl
        obtain ⟨x', hx'⟩ := hb ⟨_, hmem b⟩ rfl
        refine ⟨x + x', ?_⟩
        rw [map_add, hx, hx', ← map_add]
        refine congrArg _ (Subtype.ext ?_)
        rw [← hy, map_add]
        rfl
    exact key t y ht

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
