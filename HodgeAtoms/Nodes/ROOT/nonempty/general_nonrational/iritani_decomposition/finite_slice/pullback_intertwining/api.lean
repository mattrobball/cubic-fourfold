module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_intertwining
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_intertwining

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The defining property of `finiteSlicePullbackIntertwining`: its body, as an iff. -/
theorem finiteSlicePullbackIntertwining_iff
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
    (nablaCz : Jc → HC ⊗[ℂ] A → HC ⊗[ℂ] A) :
    finiteSlicePullbackIntertwining bT bX bZ ψB ψC nablaTb nablaTd nablaTz nablaXb nablaXd nablaXz nablaCb nablaCd nablaCz ↔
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
        nablaXz (base s) = base t ∧ ∀ j, nablaCz j (center j s) = center j t) := by
  rfl

end HodgeAtoms
