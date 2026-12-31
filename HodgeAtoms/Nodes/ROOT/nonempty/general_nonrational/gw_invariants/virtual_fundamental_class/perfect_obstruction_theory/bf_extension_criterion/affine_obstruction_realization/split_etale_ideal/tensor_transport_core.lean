module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

public section

open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u v

/-- The additive map `b ⊗ j ↦ w b ⊗ z j`, for ring maps `w : B →+ B'` (multiplicative,
unital), a ring equivalence `w0 : S ≃+* S'` and an additive map `z : J →+ M` linear over
`w0`. Step of `split_square_zero_etale_ideal`. -/
theorem splitEtale_tensor_transport_add
    {S B : Type u} {S' B' : Type v} [CommRing S] [CommRing S'] [CommRing B] [CommRing B']
    [Algebra S B] [Algebra S' B']
    {J : Type u} [AddCommGroup J] [Module S J]
    {M : Type v} [AddCommGroup M] [Module S' M]
    (w0 : S ≃+* S') (wv : B →+ B') (z : J →+ M)
    (hw : ∀ s : S, wv (algebraMap S B s) = algebraMap S' B' (w0 s))
    (zs : ∀ (s : S) (j : J), z (s • j) = w0 s • z j)
    (hwv_mul : ∀ a b : B, wv (a * b) = wv a * wv b)
    (_hwv_one : wv 1 = 1) :
    ∃ d : (B ⊗[S] J) →+ (B' ⊗[S'] M), ∀ (b : B) (j : J), d (b ⊗ₜ j) = wv b ⊗ₜ z j := by
  let χ : B →+ J →+ (B' ⊗[S'] M) :=
    { toFun := fun b =>
        { toFun := fun j => wv b ⊗ₜ z j
          map_zero' := by
            show wv b ⊗ₜ z 0 = 0
            rw [show z 0 = 0 from map_zero z]
            exact TensorProduct.tmul_zero (R := S') (N := M) (wv b)
          map_add' := fun j₁ j₂ => by
            show wv b ⊗ₜ z (j₁ + j₂) = wv b ⊗ₜ z j₁ + wv b ⊗ₜ z j₂
            rw [show z (j₁ + j₂) = z j₁ + z j₂ from map_add z j₁ j₂]
            exact TensorProduct.tmul_add (R := S') (N := M) (wv b) (z j₁) (z j₂) }
      map_zero' := by
        ext j
        show wv 0 ⊗ₜ z j = 0
        rw [show wv 0 = 0 from map_zero wv]
        exact TensorProduct.zero_tmul (R := S') (M := B') (z j)
      map_add' := fun b₁ b₂ => by
        ext j
        show wv (b₁ + b₂) ⊗ₜ z j = wv b₁ ⊗ₜ z j + wv b₂ ⊗ₜ z j
        rw [show wv (b₁ + b₂) = wv b₁ + wv b₂ from map_add wv b₁ b₂]
        exact TensorProduct.add_tmul (R := S') (N := M) (wv b₁) (wv b₂) (z j) }
  have hbal : ∀ (s : S) (b : B) (j : J), χ (s • b) j = χ b (s • j) := by
    intro s b j
    show wv (s • b) ⊗ₜ z j = wv b ⊗ₜ z (s • j)
    rw [Algebra.smul_def s b, hwv_mul, hw, zs]
    have ha : (algebraMap S' B') (w0 s) * wv b = w0 s • wv b := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [ha]
    exact (TensorProduct.smul_tmul' (R := S') (r := w0 s) (m := wv b) (n := z j)).symm.trans
      (TensorProduct.tmul_smul (R := S') (r := w0 s) (x := wv b) (y := z j)).symm
  exact ⟨TensorProduct.liftAddHom χ hbal, fun b j => rfl⟩

end HodgeAtoms.Stack

namespace HodgeAtoms.Stack

/-- The additive map in the reverse direction, from `B' ⊗[S'] M` to `B ⊗[S] J`, for additive
inverse maps of the rings and modules. Step of `split_square_zero_etale_ideal`. -/
theorem splitEtale_tensor_transport_add_inv
    {S B : Type u} {S' B' : Type v} [CommRing S] [CommRing S'] [CommRing B] [CommRing B']
    [Algebra S B] [Algebra S' B']
    {J : Type u} [AddCommGroup J] [Module S J]
    {M : Type v} [AddCommGroup M] [Module S' M]
    (w0 : S ≃+* S') (wvi : B' →+ B) (zi : M →+ J)
    (hw : ∀ s : S, wvi (algebraMap S' B' (w0 s)) = algebraMap S B s)
    (zs : ∀ (s : S) (m : M), zi (w0 s • m) = s • zi m)
    (hwvi_mul : ∀ a b : B', wvi (a * b) = wvi a * wvi b)
    (_hwvi_one : wvi 1 = 1) :
    ∃ di : (B' ⊗[S'] M) →+ (B ⊗[S] J),
      ∀ (b : B') (m : M), di (b ⊗ₜ m) = wvi b ⊗ₜ zi m := by
  let χ : B' →+ M →+ (B ⊗[S] J) :=
    { toFun := fun b =>
        { toFun := fun m => wvi b ⊗ₜ zi m
          map_zero' := by
            show wvi b ⊗ₜ zi 0 = 0
            rw [show zi 0 = 0 from map_zero zi]
            exact TensorProduct.tmul_zero (R := S) (N := J) (wvi b)
          map_add' := fun m₁ m₂ => by
            show wvi b ⊗ₜ zi (m₁ + m₂) = wvi b ⊗ₜ zi m₁ + wvi b ⊗ₜ zi m₂
            rw [show zi (m₁ + m₂) = zi m₁ + zi m₂ from map_add zi m₁ m₂]
            exact TensorProduct.tmul_add (R := S) (N := J) (wvi b) (zi m₁) (zi m₂) }
      map_zero' := by
        ext m
        show wvi 0 ⊗ₜ zi m = 0
        rw [show wvi 0 = 0 from map_zero wvi]
        exact TensorProduct.zero_tmul (R := S) (M := B) (zi m)
      map_add' := fun b₁ b₂ => by
        ext m
        show wvi (b₁ + b₂) ⊗ₜ zi m = wvi b₁ ⊗ₜ zi m + wvi b₂ ⊗ₜ zi m
        rw [show wvi (b₁ + b₂) = wvi b₁ + wvi b₂ from map_add wvi b₁ b₂]
        exact TensorProduct.add_tmul (R := S) (N := J) (wvi b₁) (wvi b₂) (zi m) }
  have hbal : ∀ (s' : S') (b : B') (m : M), χ (s' • b) m = χ b (s' • m) := by
    intro s' b m
    have hs : w0 (w0.symm s') = s' := by simp
    have h1 : wvi (s' • b) = w0.symm s' • wvi b := by
      rw [Algebra.smul_def s' b, hwvi_mul]
      have hw' : wvi (algebraMap S' B' s') = algebraMap S B (w0.symm s') := by
        have h6 : (algebraMap S' B') s' = (algebraMap S' B') (w0 (w0.symm s')) := by rw [hs]
        rw [h6, hw]
      rw [hw', Algebra.smul_def (w0.symm s') (wvi b)]
    have h2 : zi (s' • m) = w0.symm s' • zi m := by
      have h5 : s' • m = w0 (w0.symm s') • m := by rw [hs]
      rw [h5, zs]
    show wvi (s' • b) ⊗ₜ zi m = wvi b ⊗ₜ zi (s' • m)
    rw [h1, h2]
    exact (TensorProduct.smul_tmul' (R := S) (r := w0.symm s') (m := wvi b) (n := zi m)).symm.trans
      (TensorProduct.tmul_smul (R := S) (r := w0.symm s') (x := wvi b) (y := zi m)).symm
  exact ⟨TensorProduct.liftAddHom χ hbal, fun b m => rfl⟩

end HodgeAtoms.Stack
