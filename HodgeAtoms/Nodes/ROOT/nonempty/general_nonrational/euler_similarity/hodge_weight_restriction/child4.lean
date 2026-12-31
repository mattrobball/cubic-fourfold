module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child3

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The restriction of the coefficient-at-`z⁰` map to the rational Hodge class parameters.
Same linear-algebra setting as `iritaniSpecializedDecompositionMap_isIso` (the specialization
and isomorphism of `Ψ₀` in `euler_intertwining.child2` and `child3`): `V` is the cohomology of
the blowup, `W` the direct sum of the cohomology of the base and of the center copies, with all
`r − 1` center summands, with `C`-bases `bV`, `bW`; `A` plays the role of `Λ_z`, `B` of the
coefficient ring after extraction, `B'` of `Λ_A`; `ev₀ : A →+* B` is the coefficient-at-`z⁰`
map and `ρ : B →+* B'` the parameter restriction `res` to `τ̃ = Σ_H t̃_H φ̃_H ∈ A_X̃` (the identity
on `𝔮` and `Q`). Here `Ψ` is Iritani's isomorphism, and `P` is any `B'`-linear map whose matrix
in the extended bases has as entries the `(ρ ∘ ev₀)`-images of the entries of the matrix of `Ψ`
(first extract the `z⁰` coefficient entrywise, then restrict the parameter to `A_X̃`). Then `P`
is an isomorphism, and the matrix of its inverse has as entries the `(ρ ∘ ev₀)`-images of the
entries of the matrix of `Ψ⁻¹`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.child4"]
theorem hodgeWeightRestrictionChild4
    {K A B B' V W ι κ : Type*} [Field K] [Ring A] [Ring B] [Ring B']
    [Algebra K A] [Algebra K B] [Algebra K B']
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (bV : Module.Basis ι K V) (bW : Module.Basis κ K W)
    (ev₀ : A →+* B) (ρ : B →+* B')
    (Ψ : A ⊗[K] V ≃ₗ[A] A ⊗[K] W)
    (P : B' ⊗[K] V →ₗ[B'] B' ⊗[K] W)
    (hP : ∀ i j,
      (bW.baseChange B').repr (P (bV.baseChange B' j)) i =
        (ρ.comp ev₀) ((bW.baseChange A).repr (Ψ (bV.baseChange A j)) i)) :
    ∃ e : B' ⊗[K] V ≃ₗ[B'] B' ⊗[K] W, (e : B' ⊗[K] V →ₗ[B'] B' ⊗[K] W) = P ∧
      ∀ j i,
        (bV.baseChange B').repr (e.symm (bW.baseChange B' j)) i =
          (ρ.comp ev₀) ((bV.baseChange A).repr (Ψ.symm (bW.baseChange A j)) i) := by
  exact iritaniSpecializedDecompositionMap_isIso bV bW (ρ.comp ev₀) Ψ P hP

end HodgeAtoms
