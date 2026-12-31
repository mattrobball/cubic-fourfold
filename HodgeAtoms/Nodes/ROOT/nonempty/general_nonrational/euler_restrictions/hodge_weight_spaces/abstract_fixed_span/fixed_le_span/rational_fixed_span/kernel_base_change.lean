module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Kernel

@[expose] public section

open scoped TensorProduct

universe u v

namespace HodgeAtoms

/-- For a flat algebra `A` over a commutative ring `R`, a scalar-extended kernel is spanned by
the scalar extensions of its kernel vectors. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span.kernel_base_change"]
theorem rationalKernel_baseChange_le_span
    {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A] [Module.Flat R A]
    {V : Type u} {W : Type v} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) :
    LinearMap.ker (f.baseChange A) ≤
      Submodule.span A (Set.range fun x : LinearMap.ker f =>
        (1 : A) ⊗ₜ[R] (x : V)) := by
  rw [LinearMap.ker_baseChange_of_flat, Submodule.baseChange_eq_span]
  apply Submodule.span_mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

end HodgeAtoms
