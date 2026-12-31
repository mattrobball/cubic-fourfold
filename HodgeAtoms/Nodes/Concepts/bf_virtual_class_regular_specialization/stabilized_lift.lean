module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.Prod

public section

set_option autoImplicit false
open scoped TensorProduct

namespace HodgeAtoms

/-- Algebraic form of the test for factoring through the stabilized closed image. -/
theorem stabilizedCone_lift
    {R A B D N L M : Type*} [CommRing R] [CommRing L] [CommRing M] [Algebra R L] [Algebra R M]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [AddCommGroup N]
    [Module R A] [Module R B] [Module R D] [Module R N]
    (j : N →ₗ[R] L) (f : A →ₗ[R] B × N) (σ : D →ₗ[R] B × N)
    (hep : Function.Surjective (f.coprod σ))
    (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] L))
    (hF : ∀ x, F (SymmetricAlgebra.ι _ _ x) =
      SymmetricAlgebra.ι _ B (f.coprod σ x).1 ⊗ₜ[R] (1 : L) +
      (1 : SymmetricAlgebra R B) ⊗ₜ[R] j (f.coprod σ x).2)
    (m : A →ₗ[R] M) (q : D →ₗ[R] M) :
    (∃! l : B × N →ₗ[R] M, (∃ ν : L →ₐ[R] M, ∀ y : N, l (0, y) = ν (j y)) ∧
      l.comp f = m ∧ l.comp σ = q) ↔
    ∃ h : (SymmetricAlgebra R B ⊗[R] L) →ₐ[R] M,
      h.comp F = SymmetricAlgebra.lift (m.coprod q) := by
  constructor
  · -- Forward: the linear lift plus `ν` give an algebra map out of the tensor product.
    rintro ⟨l, ⟨⟨ν, hν⟩, hlf, hlσ⟩, -⟩
    refine ⟨Algebra.TensorProduct.productMap
      (SymmetricAlgebra.lift (l.comp (LinearMap.inl R B N))) ν, ?_⟩
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    rintro ⟨a, d⟩
    have hfa : l (f a) = m a := LinearMap.congr_fun hlf a
    have hqd : l (σ d) = q d := LinearMap.congr_fun hlσ d
    have hlp : l ((f.coprod σ) (a, d)) = m a + q d := by
      simp only [LinearMap.coprod_apply]
      rw [map_add, hfa, hqd]
    show ((Algebra.TensorProduct.productMap
        (SymmetricAlgebra.lift (l.comp (LinearMap.inl R B N))) ν).comp F)
        (SymmetricAlgebra.ι _ _ (a, d)) =
      SymmetricAlgebra.lift (m.coprod q) (SymmetricAlgebra.ι _ _ (a, d))
    simp only [AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.inl_apply, hF,
      map_add, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, one_mul,
      LinearMap.comp_apply]
    rw [← hν, ← map_add]
    have hpp : (((f.coprod σ) (a, d)).1, (0 : N)) + (0, ((f.coprod σ) (a, d)).2) =
        (f.coprod σ) (a, d) :=
      Prod.ext (add_zero _) (zero_add _)
    rw [hpp, hlp]
    simp only [LinearMap.coprod_apply]
  · -- Reverse: restrict the algebra map to the two tensor factors.
    rintro ⟨h, hh⟩
    set ν := h.comp Algebra.TensorProduct.includeRight with hνdef
    set bl := (h.comp Algebra.TensorProduct.includeLeft).toLinearMap.comp
      (SymmetricAlgebra.ι R B) with hbldef
    set l := bl.coprod (ν.toLinearMap.comp j) with hldef
    have hkey : ∀ x, l ((f.coprod σ) x) = (m.coprod q) x := by
      intro x
      have hx := DFunLike.congr_fun hh (SymmetricAlgebra.ι _ _ x)
      simp only [AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply] at hx
      rw [hF, map_add] at hx
      have hleft : h (SymmetricAlgebra.ι _ B (f.coprod σ x).1 ⊗ₜ[R] (1 : L)) =
          bl (f.coprod σ x).1 := by
        have e : (SymmetricAlgebra.ι R B (f.coprod σ x).1 ⊗ₜ[R] (1 : L)) =
            (Algebra.TensorProduct.includeLeft :
              SymmetricAlgebra R B →ₐ[R] (SymmetricAlgebra R B ⊗[R] L))
              (SymmetricAlgebra.ι R B (f.coprod σ x).1) :=
          (Algebra.TensorProduct.includeLeft_apply _).symm
        rw [e]
        rfl
      have hright : h ((1 : SymmetricAlgebra R B) ⊗ₜ[R] j (f.coprod σ x).2) =
          (ν.toLinearMap.comp j) (f.coprod σ x).2 := by
        rw [← Algebra.TensorProduct.includeRight_apply]
        rfl
      rw [hleft, hright] at hx
      rw [hldef, LinearMap.coprod_apply]
      exact hx
    have hf' : ∀ a, l (f a) = m a := by
      intro a
      have ha := hkey (a, 0)
      simpa using ha
    have hσ' : ∀ d, l (σ d) = q d := by
      intro d
      have hd := hkey (0, d)
      simpa using hd
    refine ⟨l, ⟨⟨ν, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro y
      rw [hldef]
      simp [LinearMap.coprod_apply]
    · ext a
      simp only [LinearMap.comp_apply]
      exact hf' a
    · ext d
      simp only [LinearMap.comp_apply]
      exact hσ' d
    · intro l' hl'
      obtain ⟨-, hl'f, hl'σ⟩ := hl'
      apply LinearMap.ext
      intro x
      obtain ⟨⟨a, d⟩, rfl⟩ := hep x
      have hfa : l' (f a) = m a := LinearMap.congr_fun hl'f a
      have hqd : l' (σ d) = q d := LinearMap.congr_fun hl'σ d
      simp only [LinearMap.coprod_apply]
      rw [map_add, map_add, hfa, hqd, hf' a, hσ' d]

end HodgeAtoms
