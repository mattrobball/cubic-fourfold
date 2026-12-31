module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_intertwining
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_intertwining.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal.api

public section
open scoped TensorProduct

namespace HodgeAtoms

/-- Assemble the base and center blocks from horizontal equations and Euler columns. -/
theorem finiteSlice_three_blocks
    {A HT HX HC K IX IZ Jc Dir Ξ : Type}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup HT] [Module ℂ HT] [AddCommGroup HX] [Module ℂ HX]
    [AddCommGroup HC] [Module ℂ HC]
    [Fintype K] [Fintype IX] [Fintype IZ] [Fintype Dir]
    (bT : K → HT) (bX : IX → HX) (bZ : IZ → HC)
    (ψB : IX → K → A) (ψC : Jc → IZ → K → A)
    (nablaTb : Dir → HT ⊗[ℂ] A → HT ⊗[ℂ] A)
    (nablaTd : Ξ → HT ⊗[ℂ] A → HT ⊗[ℂ] A) (nablaTz : HT ⊗[ℂ] A → HT ⊗[ℂ] A)
    (nablaXb : Dir → HX ⊗[ℂ] A → HX ⊗[ℂ] A)
    (nablaXd : Ξ → HX ⊗[ℂ] A → HX ⊗[ℂ] A) (nablaXz : HX ⊗[ℂ] A → HX ⊗[ℂ] A)
    (nablaCb : Jc → Dir → HC ⊗[ℂ] A → HC ⊗[ℂ] A)
    (nablaCd : Jc → Ξ → HC ⊗[ℂ] A → HC ⊗[ℂ] A)
    (nablaCz : Jc → HC ⊗[ℂ] A → HC ⊗[ℂ] A)
    (h₁ : finiteSliceHorizontal bT bX ψB nablaTb nablaXb nablaTd nablaXd ∧
      ∀ j, finiteSliceHorizontal bT bZ (ψC j) nablaTb (nablaCb j) nablaTd (nablaCd j))
    (e₁ : finiteSliceEulerColumns bT bX ψB nablaTb nablaXb nablaTd nablaXd nablaTz nablaXz ∧
      ∀ j, finiteSliceEulerColumns bT bZ (ψC j) nablaTb (nablaCb j) nablaTd (nablaCd j)
        nablaTz (nablaCz j)) :
    finiteSlicePullbackIntertwining bT bX bZ ψB ψC nablaTb nablaTd nablaTz
      nablaXb nablaXd nablaXz nablaCb nablaCd nablaCz := by
    have hx := (finiteSliceHorizontal_iff _ _ _ _ _ _ _).mp h₁.1
    have hc := fun j => (finiteSliceHorizontal_iff _ _ _ _ _ _ _).mp (h₁.2 j)
    have ex := finiteSlice_of_horizontal_euler _ _ _ _ _ _ _ _ _ h₁.1 e₁.1
    have ec := fun j => finiteSlice_of_horizontal_euler _ _ _ _ _ _ _ _ _ (h₁.2 j) (e₁.2 j)
    apply (finiteSlicePullbackIntertwining_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    exact fun s t => ⟨fun k hk => ⟨hx.1 k s t hk, fun j => (hc j).1 k s t hk⟩,
      fun ξ hξ => ⟨hx.2 ξ s t hξ, fun j => (hc j).2 ξ s t hξ⟩,
      fun hst => ⟨ex s t hst, fun j => ec j s t hst⟩⟩


end HodgeAtoms
