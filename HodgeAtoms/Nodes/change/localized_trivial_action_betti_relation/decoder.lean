module

public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi

public section

open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

theorem towerCoefficientDecoder (X : StackInGroupoids.{0})
    {R V : Type*} [AddCommGroup R] [Module ℚ R] [AddCommGroup V] [Module ℚ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℤ) (c : ι → R)
    (A : (∀ i, rationalChowGroup X (d i)) →ₗ[ℚ] V) (hA : Function.Injective A) :
    ∃ B : V →ₗ[ℚ] DirectSum ℕ (fun n => R ⊗[ℚ] rationalChowGroup X (n : ℤ)),
      ∀ (i : ι) (n : ℕ) (h : (n : ℤ) = d i) (x : rationalChowGroup X (n : ℤ)),
        B (A (Pi.single i (rationalChowReindex h x))) =
          DirectSum.lof ℚ ℕ (fun k => R ⊗[ℚ] rationalChowGroup X (k : ℤ)) n (c i ⊗ₜ[ℚ] x) := by
  classical
  obtain ⟨L, hL⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  let T := fun n : ℕ => R ⊗[ℚ] rationalChowGroup X (n : ℤ)
  let f : ∀ i, rationalChowGroup X (d i) →ₗ[ℚ] DirectSum ℕ T := fun i =>
    if e : 0 ≤ d i then
      (DirectSum.lof ℚ ℕ T (d i).toNat).comp
        ((TensorProduct.mk ℚ R _ (c i)).comp (rationalChowReindex (Int.toNat_of_nonneg e).symm))
    else 0
  refine ⟨(∑ j, (f j).comp (LinearMap.proj j)).comp L, ?_⟩
  intro i n h x
  have hl (z) : L (A z) = z := LinearMap.congr_fun hL z
  rw [LinearMap.comp_apply, hl, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
    dsimp only [f]
    rw [dite_eq_left (show 0 ≤ d i by omega), LinearMap.comp_apply, LinearMap.comp_apply,
      rationalChowReindex_trans, TensorProduct.mk_apply]
    have aux (k : ℕ) (hk : (n : ℤ) = (k : ℤ)) :
        DirectSum.lof ℚ ℕ T k (c i ⊗ₜ[ℚ] rationalChowReindex hk x) =
          DirectSum.lof ℚ ℕ T n (c i ⊗ₜ[ℚ] x) := by
      obtain rfl : n = k := by omega
      rw [rationalChowReindex_rfl]
    exact aux _ _
  · intro j _ hji
    rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hji, map_zero]
  · simp

end HodgeAtoms.Stack
