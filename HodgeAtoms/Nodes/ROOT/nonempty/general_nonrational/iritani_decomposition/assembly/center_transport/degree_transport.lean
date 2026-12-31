module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_degree_piece_public.gradedTensorDegreePiece

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- If `e : (⨁ n, V n) ≃ₗ[ℂ] (⨁ n, W n)` has inverse `DirectSum.lmap f` for linear maps
`f n : W n →ₗ[ℂ] V n`, then for every weight `w` the map `e.rTensor A` sends the total
degree `w` part of `(⨁ n, V n) ⊗[ℂ] A` into the total degree `w` part of `(⨁ n, W n) ⊗[ℂ] A`,
where the total degree `w` part is the sum over `n` of the images of `V n ⊗[ℂ] piece (w - n)`. -/
theorem gradedTensorDegreePiece_rTensor_mem
    {V W : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    [∀ n, AddCommGroup (W n)] [∀ n, Module ℂ (W n)]
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (piece : ℤ → Submodule ℂ A)
    (f : ∀ n, W n →ₗ[ℂ] V n)
    (e : (⨁ n, V n) ≃ₗ[ℂ] (⨁ n, W n))
    (he : ∀ y, e.symm y = DirectSum.lmap f y)
    (w : ℤ) {x : (⨁ n, V n) ⊗[ℂ] A}
    (hx : x ∈ gradedTensorDegreePiece (V := V) piece w) :
    e.rTensor A x ∈ gradedTensorDegreePiece (V := W) piece w := by
  have hbi : Function.Bijective (DirectSum.lmap f) := by
    have h : ⇑(DirectSum.lmap f) = ⇑e.symm := funext (fun y => (he y).symm)
    rw [h]
    exact LinearEquiv.bijective e.symm
  have hfinj : ∀ n, Function.Injective (f n) := (DirectSum.lmap_injective f).mp hbi.injective
  have hfsurj : ∀ n, Function.Surjective (f n) := (DirectSum.lmap_surjective f).mp hbi.surjective
  have hbij : ∀ n, Function.Bijective (f n) := fun n => ⟨hfinj n, hfsurj n⟩
  have hcomp : DirectSum.lmap f ∘ₗ e.toLinearMap = LinearMap.id := by
    rw [LinearMap.ext_iff]
    intro y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
    rw [← he]
    exact LinearEquiv.symm_apply_apply e y
  have hgen : ∀ (n : ℕ) (a : V n), ∃ b : W n,
      e (DirectSum.lof ℂ ℕ V n a) = DirectSum.lof ℂ ℕ W n b := by
    intro n a
    refine ⟨(LinearEquiv.ofBijective (f n) (hbij n)).symm a,
      hbi.injective ?_⟩
    have h1 : DirectSum.lmap f (e (DirectSum.lof ℂ ℕ V n a)) =
        DirectSum.lof ℂ ℕ V n a := by
      have h := (LinearMap.ext_iff.mp hcomp) (DirectSum.lof ℂ ℕ V n a)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
      exact h
    have h2 : DirectSum.lmap f (DirectSum.lof ℂ ℕ W n
        ((LinearEquiv.ofBijective (f n) (hbij n)).symm a)) =
        DirectSum.lof ℂ ℕ V n a := by
      rw [DirectSum.lmap_lof]
      have h3 := LinearEquiv.apply_symm_apply
        (LinearEquiv.ofBijective (f n) (hbij n)) a
      simp only [LinearEquiv.ofBijective_apply] at h3
      exact congrArg (DirectSum.lof ℂ ℕ V n) h3
    exact h1.trans h2.symm
  let S := (gradedTensorDegreePiece (V := W) piece w).comap (e.rTensor A).toLinearMap
  have hle : gradedTensorDegreePiece (V := V) piece w ≤ S := by
    refine iSup_le fun n => ?_
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul a q =>
        rw [TensorProduct.map_tmul]
        rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.rTensor_tmul]
        obtain ⟨b, hb⟩ := hgen n a
        rw [hb]
        exact Submodule.mem_iSup_of_mem n
          ⟨b ⊗ₜ[ℂ] q, TensorProduct.map_tmul _ _ _ _⟩
  exact Submodule.mem_comap.mp (hle hx)

end HodgeAtoms
