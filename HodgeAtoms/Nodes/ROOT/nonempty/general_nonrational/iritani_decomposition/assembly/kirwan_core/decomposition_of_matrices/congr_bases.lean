module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_intertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Replacing the basis functions of `finiteSlicePullbackIntertwining` by equal functions preserves
the predicate. -/
theorem finiteSlicePullbackIntertwining_congr_bases
    {A HT HX HC K IX IZ Jc Dir Ξ : Type}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup HT] [Module ℂ HT]
    [AddCommGroup HX] [Module ℂ HX]
    [AddCommGroup HC] [Module ℂ HC]
    [Fintype K] [Fintype IX] [Fintype IZ]
    {bT bT' : K → HT} {bX bX' : IX → HX} {bZ bZ' : IZ → HC}
    (hT : bT = bT') (hX : bX = bX') (hZ : bZ = bZ')
    {ψB : IX → K → A} {ψC : Jc → IZ → K → A}
    {dT : Dir → HT ⊗[ℂ] A → HT ⊗[ℂ] A}
    {qT : Ξ → HT ⊗[ℂ] A → HT ⊗[ℂ] A}
    {zT : HT ⊗[ℂ] A → HT ⊗[ℂ] A}
    {dX : Dir → HX ⊗[ℂ] A → HX ⊗[ℂ] A}
    {qX : Ξ → HX ⊗[ℂ] A → HX ⊗[ℂ] A}
    {zX : HX ⊗[ℂ] A → HX ⊗[ℂ] A}
    {dZ : Jc → Dir → HC ⊗[ℂ] A → HC ⊗[ℂ] A}
    {qZ : Jc → Ξ → HC ⊗[ℂ] A → HC ⊗[ℂ] A}
    {zZ : Jc → HC ⊗[ℂ] A → HC ⊗[ℂ] A}
    (h : finiteSlicePullbackIntertwining bT bX bZ ψB ψC dT qT zT dX qX zX dZ qZ zZ) :
    finiteSlicePullbackIntertwining bT' bX' bZ' ψB ψC dT qT zT dX qX zX dZ qZ zZ := by
  subst hT hX hZ
  exact h

/-- Replacing the basis functions of `finiteSlicePullbackIsometry` by equal functions preserves the
predicate. -/
theorem finiteSlicePullbackIsometry_congr_bases
    {A HT HX HC K IX IZ Jc : Type}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup HT] [Module ℂ HT]
    [AddCommGroup HX] [Module ℂ HX]
    [AddCommGroup HC] [Module ℂ HC]
    [Fintype K] [Fintype IX] [Fintype IZ] [Fintype Jc]
    {bT bT' : K → HT} {bX bX' : IX → HX} {bZ bZ' : IZ → HC}
    (hT : bT = bT') (hX : bX = bX') (hZ : bZ = bZ')
    {ψB : IX → K → A} {ψC : Jc → IZ → K → A}
    {BT : HT ⊗[ℂ] A →ₗ[ℂ] HT ⊗[ℂ] A →ₗ[ℂ] A}
    {BX : HX ⊗[ℂ] A →ₗ[ℂ] HX ⊗[ℂ] A →ₗ[ℂ] A}
    {BC : HC ⊗[ℂ] A →ₗ[ℂ] HC ⊗[ℂ] A →ₗ[ℂ] A}
    (h : finiteSlicePullbackIsometry bT bX bZ ψB ψC BT BX BC) :
    finiteSlicePullbackIsometry bT' bX' bZ' ψB ψC BT BX BC := by
  subst hT hX hZ
  exact h

end HodgeAtoms
