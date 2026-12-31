module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Isometry of a comparison matrix over a coefficient ring `A`, for already-typed `A`-valued
pairings on `HT ⊗[ℂ] A`, `HX ⊗[ℂ] A` and `HC ⊗[ℂ] A`. For coordinate vectors `s, t : K → A`, the
blowup pairing is evaluated at the source sections `∑ k, bT k ⊗ s k` and `∑ k, bT k ⊗ t k`
themselves; the other side is the base pairing plus the sum of the center pairings of their
images, where the images are the left `A`-linear base and center sections
`∑ i, bX i ⊗ ∑ k, s k * ψB i k` and `∑ i, bZ i ⊗ ∑ k, s k * ψC j i k`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry"]
def finiteSlicePullbackIsometry
    {A HT HX HC K IX IZ Jc : Type}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup HT] [Module ℂ HT] [AddCommGroup HX] [Module ℂ HX]
    [AddCommGroup HC] [Module ℂ HC]
    [Fintype K] [Fintype IX] [Fintype IZ] [Fintype Jc]
    (bT : K → HT) (bX : IX → HX) (bZ : IZ → HC)
    (ψB : IX → K → A) (ψC : Jc → IZ → K → A)
    (pairT : HT ⊗[ℂ] A →ₗ[ℂ] HT ⊗[ℂ] A →ₗ[ℂ] A)
    (pairX : HX ⊗[ℂ] A →ₗ[ℂ] HX ⊗[ℂ] A →ₗ[ℂ] A)
    (pairC : HC ⊗[ℂ] A →ₗ[ℂ] HC ⊗[ℂ] A →ₗ[ℂ] A) : Prop :=
  let source (s : K → A) : HT ⊗[ℂ] A := ∑ k, bT k ⊗ₜ[ℂ] s k
  let base (s : K → A) : HX ⊗[ℂ] A := ∑ i, bX i ⊗ₜ[ℂ] ∑ k, s k * ψB i k
  let center (j : Jc) (s : K → A) : HC ⊗[ℂ] A := ∑ i, bZ i ⊗ₜ[ℂ] ∑ k, s k * ψC j i k
  ∀ s t : K → A,
    pairT (source s) (source t) =
      pairX (base s) (base t) + ∑ j, pairC (center j s) (center j t)

end HodgeAtoms
