module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Let an intertwining equivalence commute with multiplication by `z`, and let its derivative
along `d` differ from the derivative of the target by multiplication by the derivatives of the
two base points. If the unit is a right unit, coefficients are separated into a `z`-residue part,
which vanishes on multiples of `z`, and a complementary part, which vanishes on the derivatives of
the base points, and `z` is not a zero divisor, then both multiplication operators and both
derivatives vanish and the equivalence commutes with `d`. -/
theorem intertwiner_residue_vanishing
    {A : Type*} [Ring A] [Algebra ℂ A] (z : A) (d : A →ₗ[ℂ] A) (P0 P1 : A → Prop)
    (hsep : ∀ a, P0 a → P1 a → a = 0) (hz0 : ∀ a, P0 (z * a))
    (hzInj : ∀ a, z * a = 0 → a = 0)
    {HX HZ : Type v} {HXt K : Type*} [AddCommGroup HX] [Module ℂ HX] [AddCommGroup HZ] [Module ℂ HZ]
    [AddCommGroup HXt] [Module ℂ HXt] [DecidableEq K]
    {ιX ιZ : Type w} [Fintype ιX] [DecidableEq ιX] [Fintype ιZ] [DecidableEq ιZ]
    (bX : Module.Basis ιX ℂ HX) (bZ : Module.Basis ιZ ℂ HZ)
    (aX : ιX → A) (aZ : K → ιZ → A)
    (hP1X : ∀ i, P1 (d (aX i))) (hP1Z : ∀ j i, P1 (d (aZ j i)))
    (starX : HX ⊗[ℂ] A → HX ⊗[ℂ] A → HX ⊗[ℂ] A)
    (starZ : K → HZ ⊗[ℂ] A → HZ ⊗[ℂ] A → HZ ⊗[ℂ] A)
    (oneX : HX ⊗[ℂ] A) (oneZ : HZ ⊗[ℂ] A)
    (hunitX : ∀ v, starX v oneX = v) (hunitZ : ∀ j v, starZ j v oneZ = v)
    (hzeroX : ∀ w, starX 0 w = 0) (hzeroZ : ∀ j w, starZ j 0 w = 0)
    (Ψ : HXt ⊗[ℂ] A ≃ (HX ⊗[ℂ] A) × (K → HZ ⊗[ℂ] A))
    (hΨz : ∀ u, Ψ (LinearMap.lTensor HXt (LinearMap.mulLeft ℂ z) u) =
      (LinearMap.lTensor HX (LinearMap.mulLeft ℂ z) (Ψ u).1,
        fun j => LinearMap.lTensor HZ (LinearMap.mulLeft ℂ z) ((Ψ u).2 j)))
    (H : ∀ u, Ψ (LinearMap.lTensor HXt (LinearMap.mulLeft ℂ z) (LinearMap.lTensor HXt d u)) =
      (LinearMap.lTensor HX (LinearMap.mulLeft ℂ z) (LinearMap.lTensor HX d (Ψ u).1) +
          starX (LinearMap.lTensor HX d (∑ i, bX i ⊗ₜ[ℂ] aX i)) (Ψ u).1,
        fun j => LinearMap.lTensor HZ (LinearMap.mulLeft ℂ z)
            (LinearMap.lTensor HZ d ((Ψ u).2 j)) +
          starZ j (LinearMap.lTensor HZ d (∑ i, bZ i ⊗ₜ[ℂ] aZ j i)) ((Ψ u).2 j))) :
    (∀ w, starX (LinearMap.lTensor HX d (∑ i, bX i ⊗ₜ[ℂ] aX i)) w = 0) ∧
    (∀ j w, starZ j (LinearMap.lTensor HZ d (∑ i, bZ i ⊗ₜ[ℂ] aZ j i)) w = 0) ∧
    LinearMap.lTensor HX d (∑ i, bX i ⊗ₜ[ℂ] aX i) = 0 ∧
    (∀ j, LinearMap.lTensor HZ d (∑ i, bZ i ⊗ₜ[ℂ] aZ j i) = 0) ∧
    (∀ u, Ψ (LinearMap.lTensor HXt d u) =
      (LinearMap.lTensor HX d (Ψ u).1, fun j => LinearMap.lTensor HZ d ((Ψ u).2 j))) ∧
    (∀ w : (HX ⊗[ℂ] A) × (K → HZ ⊗[ℂ] A),
      Ψ.symm (LinearMap.lTensor HX d w.1, fun j => LinearMap.lTensor HZ d (w.2 j)) =
        LinearMap.lTensor HXt d (Ψ.symm w)) := by
  -- Coordinates of a tensor in a basis of the left factor.
  have hco : ∀ {H : Type v} {ι : Type w} [AddCommGroup H] [Module ℂ H] [DecidableEq ι]
      (b : Module.Basis ι ℂ H) (f : A →ₗ[ℂ] A) (y : H ⊗[ℂ] A) (i : ι),
      TensorProduct.equivFinsuppOfBasisLeft b (LinearMap.lTensor H f y) i =
        f (TensorProduct.equivFinsuppOfBasisLeft b y i) := by
    intro H ι _ _ _ b f y i
    induction y using TensorProduct.inductionOn with
    | tmul h a => simp
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  have hext : ∀ {H : Type v} {ι : Type w} [AddCommGroup H] [Module ℂ H] [DecidableEq ι]
      (b : Module.Basis ι ℂ H) (y : H ⊗[ℂ] A),
      (∀ i, TensorProduct.equivFinsuppOfBasisLeft b y i = 0) → y = 0 := by
    intro H ι _ _ _ b y hy
    apply (TensorProduct.equivFinsuppOfBasisLeft (N := A) b).injective
    rw [map_zero]
    exact Finsupp.ext hy
  have hsum : ∀ {H : Type v} {ι : Type w} [AddCommGroup H] [Module ℂ H] [Fintype ι] [DecidableEq ι]
      (b : Module.Basis ι ℂ H) (a : ι → A) (i : ι),
      TensorProduct.equivFinsuppOfBasisLeft b
        (LinearMap.lTensor H d (∑ j, b j ⊗ₜ[ℂ] a j)) i = d (a i) := by
    intro H ι _ _ _ _ b a i
    rw [hco]
    congr 1
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  -- Multiplication by `z` in coordinates.
  have hzco : ∀ {H : Type v} {ι : Type w} [AddCommGroup H] [Module ℂ H] [DecidableEq ι]
      (b : Module.Basis ι ℂ H) (y : H ⊗[ℂ] A) (i : ι),
      TensorProduct.equivFinsuppOfBasisLeft b
          (LinearMap.lTensor H (LinearMap.mulLeft ℂ z) y) i =
        z * TensorProduct.equivFinsuppOfBasisLeft b y i := by
    intro H ι _ _ _ b y i
    rw [hco, LinearMap.mulLeft_apply]
  have hXeq : ∀ u, LinearMap.lTensor HX (LinearMap.mulLeft ℂ z)
      ((Ψ (LinearMap.lTensor HXt d u)).1 - LinearMap.lTensor HX d (Ψ u).1) =
      starX (LinearMap.lTensor HX d (∑ i, bX i ⊗ₜ[ℂ] aX i)) (Ψ u).1 := by
    intro u
    have h1 := (congrArg Prod.fst (hΨz (LinearMap.lTensor HXt d u))).symm.trans
      (congrArg Prod.fst (H u))
    dsimp only at h1
    rw [map_sub, h1, add_sub_cancel_left]
  have hZeq : ∀ j u, LinearMap.lTensor HZ (LinearMap.mulLeft ℂ z)
      ((Ψ (LinearMap.lTensor HXt d u)).2 j - LinearMap.lTensor HZ d ((Ψ u).2 j)) =
      starZ j (LinearMap.lTensor HZ d (∑ i, bZ i ⊗ₜ[ℂ] aZ j i)) ((Ψ u).2 j) := by
    intro j u
    have h1 := (congrFun (congrArg Prod.snd (hΨz (LinearMap.lTensor HXt d u))) j).symm.trans
      (congrFun (congrArg Prod.snd (H u)) j)
    dsimp only at h1
    rw [map_sub, h1, add_sub_cancel_left]
  have hvX : LinearMap.lTensor HX d (∑ i, bX i ⊗ₜ[ℂ] aX i) = 0 := by
    refine hext bX _ fun i => hsep _ ?_ ?_
    · obtain ⟨u, hu⟩ : ∃ u, (Ψ u).1 = oneX := ⟨Ψ.symm (oneX, 0), by rw [Ψ.apply_symm_apply]⟩
      have h1 := hXeq u
      rw [hu, hunitX] at h1
      rw [← h1, hzco]
      exact hz0 _
    · rw [hsum]
      exact hP1X i
  have hvZ : ∀ j, LinearMap.lTensor HZ d (∑ i, bZ i ⊗ₜ[ℂ] aZ j i) = 0 := by
    intro j
    refine hext bZ _ fun i => hsep _ ?_ ?_
    · obtain ⟨u, hu⟩ : ∃ u, (Ψ u).2 j = oneZ :=
        ⟨Ψ.symm (0, fun _ => oneZ), by rw [Ψ.apply_symm_apply]⟩
      have h1 := hZeq j u
      rw [hu, hunitZ] at h1
      rw [← h1, hzco]
      exact hz0 _
    · rw [hsum]
      exact hP1Z j i
  have hsX : ∀ w, starX (LinearMap.lTensor HX d (∑ i, bX i ⊗ₜ[ℂ] aX i)) w = 0 := by
    intro w
    rw [hvX, hzeroX]
  have hsZ : ∀ j w, starZ j (LinearMap.lTensor HZ d (∑ i, bZ i ⊗ₜ[ℂ] aZ j i)) w = 0 := by
    intro j w
    rw [hvZ, hzeroZ]
  have hcomm : ∀ u, Ψ (LinearMap.lTensor HXt d u) =
      (LinearMap.lTensor HX d (Ψ u).1, fun j => LinearMap.lTensor HZ d ((Ψ u).2 j)) := by
    intro u
    refine Prod.ext (sub_eq_zero.mp ?_) (funext fun j => sub_eq_zero.mp ?_)
    · refine hext bX _ fun i => hzInj _ ?_
      rw [← hzco, hXeq, hsX, map_zero, Finsupp.zero_apply]
    · refine hext bZ _ fun i => hzInj _ ?_
      rw [← hzco, hZeq, hsZ, map_zero, Finsupp.zero_apply]
  refine ⟨hsX, hsZ, hvX, hvZ, hcomm, fun w => ?_⟩
  have h := hcomm (Ψ.symm w)
  rw [Ψ.apply_symm_apply] at h
  rw [← h, Ψ.symm_apply_apply]

end HodgeAtoms
