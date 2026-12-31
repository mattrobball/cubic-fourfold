module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.Reduced
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Basic.Complex.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Order.SuccPred.Fin

@[expose] public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

/-- The identity of `Spec ℂ` is projective, with the presentation by the point `[1]` in
`ℙ⁰`. -/
theorem complexSpecIdentity_isProjective : IsProjective (𝟙 (Spec (CommRingCat.of ℂ))) := by
  let v : Fin 1 → ℂ := fun _ => 1
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    exact one_ne_zero h0
  let j := ComplexProjectiveSpace.vectorToProjectiveSpace v hv
  have hj := ComplexProjectiveSpace.vectorToProjectiveSpace_toBase v hv
  let _ : IsClosedImmersion j := AlgebraicGeometry.isClosedImmersion_of_comp_eq_id _ _ hj
  exact ⟨⟨⟨0, j, hj⟩⟩⟩


end HodgeAtoms
