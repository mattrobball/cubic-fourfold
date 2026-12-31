module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.betti_degree_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.degreewise_betti_finite_dimensional
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.ModelTheory.Basic
import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.Category.TopCat.Monoidal
public import TauCeti.AlgebraicTopology.Cohomology.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- The direct sum over all nonnegative degrees of the rational singular cohomology groups of the
analytic complex points of a smooth, proper, nonempty projective scheme over `ℂ` is finite
dimensional over `ℚ`. Each summand is the actual `TauCeti.singularCohomologyFunctor` group. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional"]
theorem finiteDimensional_smoothProjectiveTotalRationalBetti
    (X : Over (Spec ↧ℂ))
    [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom]
    (hX : Nonempty X.left) :
    FiniteDimensional ℚ (DirectSum ℕ (fun k : ℕ =>
      (TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℚ (ULift.{u} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{u} ℚ)) k).obj
          (Opposite.op (TopCat.of (ComplexPoint X))))) := by
  classical
  obtain ⟨N, hzero⟩ := HodgeAtoms.smoothProjectiveComplexBettiDegreeSupport X hX
  let B : ℕ → Type u := fun k =>
    (TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℚ (ULift.{u} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{u} ℚ)) k).obj
        (Opposite.op (TopCat.of (ComplexPoint X)))
  let S : Fin (N + 1) → Submodule ℚ (DirectSum ℕ B) :=
    fun i ↦ LinearMap.range (DirectSum.lof ℚ ℕ B i.val)
  have hfinite (i : Fin (N + 1)) : FiniteDimensional ℚ (S i) := by
    exact @FiniteDimensional.of_surjective ℚ (B i.val)
      inferInstance inferInstance inferInstance (S i) inferInstance inferInstance
      (LinearMap.rangeRestrict (DirectSum.lof ℚ ℕ B i.val))
      (DirectSum.lof ℚ ℕ B i.val).surjective_rangeRestrict
      (HodgeAtoms.finiteDimensional_smoothProjectiveRationalBetti X hX i.val)
  let U : Submodule ℚ (DirectSum ℕ B) := ⨆ i, S i
  have hU : U = ⊤ := by
    apply Submodule.eq_top_iff'.2
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem U
    | of k b =>
        by_cases hk : k ≤ N
        · let i : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
          exact Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ b)
        · have hNk : N < k := Nat.lt_of_not_ge hk
          have hb : b = 0 := (hzero k hNk).elim b 0
          simp [hb]
    | add x y hx hy => exact U.add_mem hx hy
  have hUfd : FiniteDimensional ℚ (↑U) := by
    exact Submodule.finiteDimensional_iSup S
  have htopfd : FiniteDimensional ℚ (↑(⊤ : Submodule ℚ (DirectSum ℕ B))) := by
    rw [← hU]
    exact hUfd
  exact (Submodule.topEquiv :
    (⊤ : Submodule ℚ (DirectSum ℕ B)) ≃ₗ[ℚ] DirectSum ℕ B).finiteDimensional

end HodgeAtoms

end
