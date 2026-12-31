module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The rank of a Cartesian bundle may be tested on objects over
algebraically closed fields, even if the stack is disconnected. -/
theorem stackFiniteLocallyFree_rank_of_geometric_tests
    {Y : StackInGroupoids.{u}} (E : StackFiniteLocallyFreeModule Y) (ρ : ℕ)
    (htest : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (x : Y.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩) (t : Spec (.of K)),
        (E.pullback ⟨Spec (.of K), x⟩).rank t = ρ) :
    ∀ (y : Y.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (E.pullback y).rank t = ρ := by
  intro y t
  let k := y.base.residueField t
  let K := AlgebraicClosure ↥k
  let u : Spec (.of K) ⟶ Spec k :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥k K))
  let g := u ≫ y.base.fromSpecResidueField t
  let z : Y.toSchPseudofunctor.CoGrothendieck :=
    ⟨Spec (.of K), (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y.fiber⟩
  let f : z ⟶ y := { base := g, fiber := 𝟙 _ }
  let a : Spec (.of K) := IsLocalRing.closedPoint K
  have h : (E.pullback z).rank a = (E.pullback y).rank (g a) :=
    stackFiniteLocallyFree_rank_hom E f a
  have hg : g a = t := Scheme.fromSpecResidueField_apply t (u a)
  rw [hg] at h
  exact h.symm.trans (htest K z.fiber a)

end HodgeAtoms.Stack
