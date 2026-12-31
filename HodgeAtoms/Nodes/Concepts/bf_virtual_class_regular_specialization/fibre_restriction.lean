module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ResidueTrdeg
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineLine

public section

open CategoryTheory AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- Reading the coefficient of a finite pushforward over a closed subscheme
can be done by summing over the corresponding restricted fibre. -/
theorem regularSpecialization_fibreRestriction (k : Type u) [Field k]
    {X Y Z T : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (p : X ⟶ Y) [IsFinite p] [p.IsOver (Spec (.of k))]
    (l : T ⟶ Y) [IsClosedImmersion l]
    (m : Z ⟶ X) [IsClosedImmersion m] (q : Z ⟶ T) [IsFinite q]
    (sq : IsPullback m q p l) (C : AlgebraicCycle X ℤ) (x : T) :
    (∑ z ∈ (q.finite_preimage_singleton x).toFinset, C (m z) * (q.residueDegree z : ℤ)) =
      AlgebraicCycle.map p height height C (l x) := by
  classical
  have hw (z : Z) : p (m z) = l (q z) := by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun f : Z ⟶ Y => f z) sq.w
  rw [AlgebraicCycle.map_height_apply k p,
    finsum_mem_eq_finite_toFinset_sum _ (p.finite_preimage_singleton (l x))]
  refine Finset.sum_bij (fun z _ => m z) ?_ ?_ ?_ ?_
  · intro z hz
    have he : q z = x := (q.finite_preimage_singleton x).mem_toFinset.mp hz
    exact (p.finite_preimage_singleton (l x)).mem_toFinset.mpr ((hw z).trans (congrArg l he))
  · exact fun _ _ _ _ h => m.isClosedEmbedding.injective h
  · intro y hy
    have he : p y = l x := (p.finite_preimage_singleton (l x)).mem_toFinset.mp hy
    have hm : y ∈ Set.range m.base := by
      rw [Stacks.Chow.range_fst_of_isPullback sq]
      exact ⟨x, he.symm⟩
    obtain ⟨z, rfl⟩ := hm
    exact ⟨z, (q.finite_preimage_singleton x).mem_toFinset.mpr (l.isClosedEmbedding.injective
      ((hw z).symm.trans he)), rfl⟩
  · intro z _
    have he := congrArg (fun f : Z ⟶ Y => f.residueDegree z) sq.w
    rw [Stacks.Chow.residueDegree_comp, Stacks.Chow.residueDegree_comp,
      Stacks.Chow.residueDegree_eq_one_of_isPreimmersion m,
      Stacks.Chow.residueDegree_eq_one_of_isPreimmersion l, mul_one, one_mul] at he
    rw [he]

end HodgeAtoms.Stack
