module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.tensor_transport_core

public section

open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u v

/-- An additive map `d : B ⊗[S] J → B' ⊗[S'] M` carrying each pure tensor `b ⊗ j` to
`wv b ⊗ z j`, for ring maps `w0 : S ≃+* S'`, `wv : B →+ B'` and `z : J →+ M` linear over
`w0`. Step of `split_square_zero_etale_ideal`. -/
theorem splitEtale_tensor_transport
    {S B : Type u} {S' B' : Type v} [CommRing S] [CommRing S'] [CommRing B] [CommRing B']
    [Algebra S B] [Algebra S' B']
    {J : Type u} [AddCommGroup J] [Module S J]
    {M : Type v} [AddCommGroup M] [Module S' M]
    (w0 : S ≃+* S') (wv : B →+ B') (z : J →+ M)
    (hw : ∀ s : S, wv (algebraMap S B s) = algebraMap S' B' (w0 s))
    (zs : ∀ (s : S) (j : J), z (s • j) = w0 s • z j)
    (hwv_mul : ∀ a b : B, wv (a * b) = wv a * wv b)
    (hwv_one : wv 1 = 1) :
    ∃ d : (B ⊗[S] J) →+ (B' ⊗[S'] M), ∀ (b : B) (j : J), d (b ⊗ₜ j) = wv b ⊗ₜ z j :=
  splitEtale_tensor_transport_add w0 wv z hw zs hwv_mul hwv_one

end HodgeAtoms.Stack

namespace HodgeAtoms.Stack

/-- The additive map `b ⊗ j ↦ w b ⊗ z j` is bijective when `w` and `z` are additive
equivalences, `w0` is a ring equivalence, all compatible with the algebra structure and
multiplication. Step of `split_square_zero_etale_ideal`. -/
theorem splitEtale_tensor_transport_bijective
    {S B : Type u} {S' B' : Type v} [CommRing S] [CommRing S'] [CommRing B] [CommRing B']
    [Algebra S B] [Algebra S' B']
    {J : Type u} [AddCommGroup J] [Module S J]
    {M : Type v} [AddCommGroup M] [Module S' M]
    (w0 : S ≃+* S') (wv : B →+ B') (wvi : B' →+ B) (z : J →+ M) (zinv : M →+ J)
    (hwv_l : ∀ b', wv (wvi b') = b') (hwv_r : ∀ b, wvi (wv b) = b)
    (hz_l : ∀ m, z (zinv m) = m) (hz_r : ∀ j, zinv (z j) = j)
    (_hw : ∀ s : S, wv (algebraMap S B s) = algebraMap S' B' (w0 s))
    (hw' : ∀ s : S, wvi (algebraMap S' B' (w0 s)) = algebraMap S B s)
    (_zs : ∀ (s : S) (j : J), z (s • j) = w0 s • z j)
    (hzi : ∀ (s : S) (m : M), zinv (w0 s • m) = s • zinv m)
    (_hwv_mul : ∀ a b : B, wv (a * b) = wv a * wv b)
    (_hwv_one : wv 1 = 1)
    (hwvi_mul : ∀ a b : B', wvi (a * b) = wvi a * wvi b)
    (hwvi_one : wvi 1 = 1)
    (d : (B ⊗[S] J) →+ (B' ⊗[S'] M))
    (hd : ∀ (b : B) (j : J), d (b ⊗ₜ j) = wv b ⊗ₜ z j) :
    Function.Bijective d := by
  obtain ⟨di, hdi⟩ := splitEtale_tensor_transport_add_inv w0 wvi zinv hw' hzi hwvi_mul hwvi_one
  have hcomp : ∀ x : B' ⊗[S'] M, d (di x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add di, map_add d, hx, hy]
    | tmul b' m =>
      rw [hdi, hd]
      show wv (wvi b') ⊗ₜ (z (zinv m)) = b' ⊗ₜ m
      rw [hwv_l, hz_l]
  have hcomp' : ∀ y : B ⊗[S] J, di (d y) = y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add d, map_add di, hx, hy]
    | tmul b j =>
      rw [hd, hdi]
      show wvi (wv b) ⊗ₜ (zinv (z j)) = b ⊗ₜ j
      rw [hwv_r, hz_r]
  exact ⟨fun x y hxy => by rw [← hcomp' x, ← hcomp' y, hxy], fun y => ⟨di y, hcomp y⟩⟩

end HodgeAtoms.Stack
