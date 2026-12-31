module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Alternating.Curry

@[expose] public section

open TauCeti

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise dual Lefschetz contraction on continuous alternating forms. In a real orthonormal
basis `b`, it sends `α` to the form `(v₁, …, v_p) ↦ ½ ∑ᵢ α(bᵢ, J bᵢ, v₁, …, v_p)`.
For orthogonal `J`, an adapted basis counts each pair `(e, J e)` twice, giving the contraction
in Ballmann, *Lectures on Kähler Manifolds*, (5.5). The half-sum defines the operator for any `J`
and any real normed coefficient space `F`. -/
@[blueprint "kahler_dual_lefschetz"]
noncomputable def kahlerDualLefschetz (J : AlmostComplexStructure V) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (p : ℕ) :
    (V [⋀^Fin (p + 2)]→L[ℝ] F) →ₗ[ℝ] (V [⋀^Fin p]→L[ℝ] F) where
  toFun α := (2⁻¹ : ℝ) • ∑ i, (α.curryLeft (b i)).curryLeft (J (b i))
  map_add' α β := by
    simp only [ContinuousAlternatingMap.curryLeft_add, add_apply,
      Finset.sum_add_distrib, smul_add]
  map_smul' c α := by
    simp only [ContinuousAlternatingMap.curryLeft_smul, smul_apply,
      Finset.smul_sum, RingHom.id_apply, smul_comm c (2⁻¹ : ℝ)]

end HodgeAtoms
