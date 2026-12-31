module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The defining property of `finiteSlicePullbackIsometry`: its body, as an iff. -/
theorem finiteSlicePullbackIsometry_iff
    {A HT HX HC K IX IZ Jc : Type}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup HT] [Module ℂ HT] [AddCommGroup HX] [Module ℂ HX]
    [AddCommGroup HC] [Module ℂ HC]
    [Fintype K] [Fintype IX] [Fintype IZ] [Fintype Jc]
    (bT : K → HT) (bX : IX → HX) (bZ : IZ → HC)
    (ψB : IX → K → A) (ψC : Jc → IZ → K → A)
    (pairT : HT ⊗[ℂ] A →ₗ[ℂ] HT ⊗[ℂ] A →ₗ[ℂ] A)
    (pairX : HX ⊗[ℂ] A →ₗ[ℂ] HX ⊗[ℂ] A →ₗ[ℂ] A)
    (pairC : HC ⊗[ℂ] A →ₗ[ℂ] HC ⊗[ℂ] A →ₗ[ℂ] A) :
    finiteSlicePullbackIsometry bT bX bZ ψB ψC pairT pairX pairC ↔
    let source (s : K → A) : HT ⊗[ℂ] A := ∑ k, bT k ⊗ₜ[ℂ] s k
    let base (s : K → A) : HX ⊗[ℂ] A := ∑ i, bX i ⊗ₜ[ℂ] ∑ k, s k * ψB i k
    let center (j : Jc) (s : K → A) : HC ⊗[ℂ] A := ∑ i, bZ i ⊗ₜ[ℂ] ∑ k, s k * ψC j i k
    ∀ s t : K → A,
      pairT (source s) (source t) =
        pairX (base s) (base t) + ∑ j, pairC (center j s) (center j t) := by
  rfl

end HodgeAtoms
