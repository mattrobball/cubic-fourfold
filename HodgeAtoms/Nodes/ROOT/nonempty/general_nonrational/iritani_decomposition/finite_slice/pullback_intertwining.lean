module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Intertwining of quantum connections by a comparison matrix over a coefficient ring `A`,
stated for already-typed operator families. The source section of `s : K → A` is
`∑ k, bT k ⊗ s k` in `HT ⊗[ℂ] A`. The comparison is left `A`-linear: its base and center
sections at `s` are `∑ i, bX i ⊗ ∑ k, s k * ψB i k` and `∑ i, bZ i ⊗ ∑ k, s k * ψC j i k`,
with the coordinate of the section on the left of the matrix entry. The ring `A` need not be
commutative (the actual one carries odd bulk variables), so this order matters.

The predicate says: whenever a source operator sends the section of `s` to the section of `t`,
the corresponding base operator sends the base section at `s` to the base section at `t`, and
likewise for every center branch `j`. This is required in every bulk direction `α : Dir`, in
every divisor direction `ξ : Ξ`, and in the grading direction `z∂_z`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_intertwining"]
def finiteSlicePullbackIntertwining
    {A HT HX HC K IX IZ Jc Dir Ξ : Type}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup HT] [Module ℂ HT] [AddCommGroup HX] [Module ℂ HX]
    [AddCommGroup HC] [Module ℂ HC]
    [Fintype K] [Fintype IX] [Fintype IZ]
    (bT : K → HT) (bX : IX → HX) (bZ : IZ → HC)
    (ψB : IX → K → A) (ψC : Jc → IZ → K → A)
    (nablaTb : Dir → HT ⊗[ℂ] A → HT ⊗[ℂ] A)
    (nablaTd : Ξ → HT ⊗[ℂ] A → HT ⊗[ℂ] A) (nablaTz : HT ⊗[ℂ] A → HT ⊗[ℂ] A)
    (nablaXb : Dir → HX ⊗[ℂ] A → HX ⊗[ℂ] A)
    (nablaXd : Ξ → HX ⊗[ℂ] A → HX ⊗[ℂ] A) (nablaXz : HX ⊗[ℂ] A → HX ⊗[ℂ] A)
    (nablaCb : Jc → Dir → HC ⊗[ℂ] A → HC ⊗[ℂ] A)
    (nablaCd : Jc → Ξ → HC ⊗[ℂ] A → HC ⊗[ℂ] A)
    (nablaCz : Jc → HC ⊗[ℂ] A → HC ⊗[ℂ] A) : Prop :=
  let source (s : K → A) : HT ⊗[ℂ] A := ∑ k, bT k ⊗ₜ[ℂ] s k
  let base (s : K → A) : HX ⊗[ℂ] A := ∑ i, bX i ⊗ₜ[ℂ] ∑ k, s k * ψB i k
  let center (j : Jc) (s : K → A) : HC ⊗[ℂ] A := ∑ i, bZ i ⊗ₜ[ℂ] ∑ k, s k * ψC j i k
  ∀ s t : K → A,
    (∀ α : Dir, nablaTb α (source s) = source t →
      nablaXb α (base s) = base t ∧
        ∀ j, nablaCb j α (center j s) = center j t) ∧
    (∀ ξ : Ξ, nablaTd ξ (source s) = source t →
      nablaXd ξ (base s) = base t ∧ ∀ j, nablaCd j ξ (center j s) = center j t) ∧
    (nablaTz (source s) = source t →
      nablaXz (base s) = base t ∧ ∀ j, nablaCz j (center j s) = center j t)

end HodgeAtoms
