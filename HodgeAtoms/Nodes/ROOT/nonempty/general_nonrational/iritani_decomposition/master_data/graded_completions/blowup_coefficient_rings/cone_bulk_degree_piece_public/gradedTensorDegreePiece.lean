module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.DirectSum.Internal
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

open scoped TensorProduct DirectSum

universe u v

namespace HodgeAtoms



/-- For a cohomologically graded module `H = ⨁ n : ℕ, V n` and an `R`-module `A` with degree
pieces `p : ℤ → Submodule R A`, the elements of total degree `w` in `H ⊗_R A`: the sum over `n`
of the images of `V n ⊗_R p (w - n)`. -/
@[blueprint "graded_tensor_degree_piece"]
noncomputable def gradedTensorDegreePiece
    {R : Type*} [CommRing R] {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
    {A : Type*} [AddCommGroup A] [Module R A] (p : ℤ → Submodule R A) (w : ℤ) :
    Submodule R ((⨁ n, V n) ⊗[R] A) :=
  ⨆ n : ℕ, LinearMap.range (TensorProduct.map (DirectSum.lof R ℕ V n) (p (w - n)).subtype)

end HodgeAtoms
