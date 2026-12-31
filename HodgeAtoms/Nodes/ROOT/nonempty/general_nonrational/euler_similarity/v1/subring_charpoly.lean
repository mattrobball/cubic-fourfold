module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly

public section

namespace HodgeAtoms

open scoped TensorProduct

/-- A square matrix over a commutative ring whose entries lie in a subring lifts to a
matrix over that subring retaining any matrix predicate `P` and lifting its characteristic
polynomial along the subring inclusion. Keeping the ambient ring abstract avoids
elaborator instance comparisons on concrete Novikov series rings. -/
theorem liftMatrixCharpolyWith {C : Type*} [CommRing C] (R : Subring C)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι C) (h : ∀ i j, N i j ∈ R)
    (P : Matrix ι ι C → Prop) (hP : P N)
    (p : Polynomial C) (hp : N.charpoly = p) :
    ∃ M : Matrix ι ι R,
      P (M.map R.subtype) ∧ M.charpoly.map R.subtype = p := by
  let M : Matrix ι ι R := fun i j => ⟨N i j, h i j⟩
  have hmap : M.map R.subtype = N := by
    ext i j
    rfl
  refine ⟨M, ?_, ?_⟩
  · rw [hmap]
    exact hP
  · rw [← Matrix.charpoly_map M R.subtype, hmap, hp]

/-- `baseChangeCharpoly` depends only on the subspace, not on the chosen preservation
proof or on a proof of equality of subspaces. -/
theorem baseChangeCharpoly_congr {K R V : Type*} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S S' : Submodule K V) (h : S = S')
    (κ : (R ⊗[K] V) →ₗ[R] (R ⊗[K] V))
    (hS : ∀ x ∈ S.baseChange R, κ x ∈ S.baseChange R)
    (hS' : ∀ x ∈ S'.baseChange R, κ x ∈ S'.baseChange R) :
    baseChangeCharpoly S κ hS = baseChangeCharpoly S' κ hS' := by
  cases h
  exact congrArg (fun h => baseChangeCharpoly S κ h) (Subsingleton.elim hS hS')

end HodgeAtoms
