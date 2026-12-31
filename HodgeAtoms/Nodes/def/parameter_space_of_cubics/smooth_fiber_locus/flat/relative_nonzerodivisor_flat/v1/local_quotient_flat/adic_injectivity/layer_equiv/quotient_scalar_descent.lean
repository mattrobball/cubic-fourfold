module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Quotient scalar descent for tensor products

The comparison is constructed from balanced pairings. Its existence theorem
includes the formulas on pure tensors in both directions.
-/

public section

open TensorProduct

/-- Quotienting the first factor by the extended ideal and the scalar ring by the
original ideal does not change its tensor product with a quotient-ring module. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.local_quotient_flat.adic_injectivity.layer_equiv.quotient_scalar_descent"]
theorem HodgeAtoms.quotientScalarDescent
    {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (I : Ideal A) (V : Type*) [AddCommGroup V] [Module (A ⧸ I) V] :
    let : Algebra A B := φ.toAlgebra
    let : Module A V := Module.compHom V (Ideal.Quotient.mk I)
    let : Algebra (A ⧸ I) (B ⧸ I.map φ) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    ∃ e : (B ⧸ I.map φ) ⊗[A ⧸ I] V ≃ₗ[B] B ⊗[A] V,
      (∀ (b : B) (v : V), e (Ideal.Quotient.mk (I.map φ) b ⊗ₜ[A ⧸ I] v) =
        b ⊗ₜ[A] v) ∧
      (∀ (b : B) (v : V), e.symm (b ⊗ₜ[A] v) =
        Ideal.Quotient.mk (I.map φ) b ⊗ₜ[A ⧸ I] v) := by
  let : Algebra A B := φ.toAlgebra
  let : Module A V := Module.compHom V (Ideal.Quotient.mk I)
  let J := I.map φ
  let : Algebra (A ⧸ I) (B ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let p : B →ₗ[B] (V →ₗ[A] B ⊗[A] V) :=
    { toFun := fun b => TensorProduct.mk A B V b
      map_add' := fun b c => by ext v; exact add_tmul b c v
      map_smul' := fun b c => by ext v; exact smul_tmul' b c v }
  have hJ : J ≤ p.ker := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change p (φ a) = 0
    ext v
    change φ a ⊗ₜ[A] v = 0
    have hav : a • v = 0 := by
      change Ideal.Quotient.mk I a • v = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
    calc
      φ a ⊗ₜ[A] v = (a • (1 : B)) ⊗ₜ[A] v := by
        rw [Algebra.smul_def, mul_one]; rfl
      _ = (1 : B) ⊗ₜ[A] (a • v) := smul_tmul a 1 v
      _ = 0 := by rw [hav, tmul_zero]
  let f := Submodule.liftQ (R := B) (M := B) (R₂ := B)
    (M₂ := V →ₗ[A] B ⊗[A] V) (τ₁₂ := RingHom.id B) J p hJ
  have hf (b : B) (v : V) : f (Ideal.Quotient.mk J b) v = b ⊗ₜ[A] v := rfl
  let pair : (B ⧸ J) →+ V →+ B ⊗[A] V :=
    LinearMap.toAddMonoidHom'.comp f.toAddMonoidHom
  have balanced : ∀ (a : A ⧸ I) (q : B ⧸ J) (v : V),
      pair (a • q) v = pair q (a • v) := by
    intro a q v
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    change f (Ideal.Quotient.mk J (a • b)) v =
      f (Ideal.Quotient.mk J b) (a • v)
    rw [hf, hf]
    exact smul_tmul a b v
  let F : (B ⧸ J) ⊗[A ⧸ I] V →ₗ[B] B ⊗[A] V :=
    { __ := TensorProduct.liftAddHom pair balanced
      map_smul' := by
        intro b x
        change (TensorProduct.liftAddHom pair balanced) (b • x) =
          b • (TensorProduct.liftAddHom pair balanced) x
        induction x with
        | add x y hx hy =>
          have hs : b • (x + y) = b • x + b • y := TensorProduct.smul_add b x y
          rw [hs, map_add, hx, hy, map_add, _root_.smul_add]
        | tmul q v =>
          rw [smul_tmul']
          change f (b • q) v = b • f q v
          rw [map_smul]
          rfl }
  let backPair : B →+ V →+ (B ⧸ J) ⊗[A ⧸ I] V :=
    { toFun := fun b =>
        (TensorProduct.mk (A ⧸ I) (B ⧸ J) V (Ideal.Quotient.mk J b)).toAddMonoidHom
      map_zero' := by ext v; simp
      map_add' := by intro b c; ext v; simp }
  have backBalanced : ∀ (a : A) (b : B) (v : V),
      backPair (a • b) v = backPair b (a • v) := by
    intro a b v
    change (Ideal.Quotient.mk I a • Ideal.Quotient.mk J b) ⊗ₜ[A ⧸ I] v =
      Ideal.Quotient.mk J b ⊗ₜ[A ⧸ I] (Ideal.Quotient.mk I a • v)
    exact smul_tmul _ _ _
  let G : B ⊗[A] V →ₗ[B] (B ⧸ J) ⊗[A ⧸ I] V :=
    { __ := TensorProduct.liftAddHom backPair backBalanced
      map_smul' := by
        intro b x
        change (TensorProduct.liftAddHom backPair backBalanced) (b • x) =
          b • (TensorProduct.liftAddHom backPair backBalanced) x
        induction x with
        | add x y hx hy =>
          rw [_root_.smul_add, map_add, hx, hy, map_add]
          exact (TensorProduct.smul_add b _ _).symm
        | tmul c v =>
          rw [smul_tmul']
          change Ideal.Quotient.mk J (b * c) ⊗ₜ[A ⧸ I] v =
            b • (Ideal.Quotient.mk J c ⊗ₜ[A ⧸ I] v)
          rfl }
  have hF (b : B) (v : V) :
      F (Ideal.Quotient.mk J b ⊗ₜ[A ⧸ I] v) = b ⊗ₜ[A] v := rfl
  have hG (b : B) (v : V) :
      G (b ⊗ₜ[A] v) = Ideal.Quotient.mk J b ⊗ₜ[A ⧸ I] v := rfl
  let e : (B ⧸ J) ⊗[A ⧸ I] V ≃ₗ[B] B ⊗[A] V :=
    { __ := F
      invFun := G
      left_inv := by
        intro x
        change G (F x) = x
        induction x with
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul q v =>
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
          rw [hF, hG]
      right_inv := by
        intro x
        change F (G x) = x
        induction x with
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul b v => rw [hG, hF] }
  exact ⟨e, hF, hG⟩
