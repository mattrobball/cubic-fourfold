module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_common_field_nonzero_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_common_field_rank

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The finite point fibre degree does not depend on a common field extension
of two representatives of one point of an algebraic stack, for a morphism
from an algebraic stack. -/
@[blueprint "finite_point_fiber_degree_common_field"]
theorem finitePointFiberDegree_common_field {F₁ F₂ : Type u} [Field F₁] [Field F₂]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (hS : IsAlgebraicStack S) (hX : IsAlgebraicStack X)
    {L : Scheme.{u}} (hL : IsSpecOfField L)
    (s₁ : L ⟶ Spec (CommRingCat.of F₁)) (s₂ : L ⟶ Spec (CommRingCat.of F₂))
    (r₁ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₁))) X)
    (r₂ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₂))) X)
    (hiso : Nonempty (((r₁.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₁))) ≅
      ((r₂.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₂))))) :
    finitePointFiberDegree p r₁ = finitePointFiberDegree p r₂ := by
  classical
  by_cases hzero₁ : finitePointFiberDegree p r₁ = 0
  · have hzero₂ : finitePointFiberDegree p r₂ = 0 := by
      by_contra hne₂
      have hne₁ := finitePointFiberDegree_common_field_nonzero_transfer
        p hS hX hL s₂ s₁ r₂ r₁ (by
          rcases hiso with ⟨e⟩
          exact ⟨e.symm⟩) hne₂
      exact hne₁ hzero₁
    rw [hzero₁, hzero₂]
  · have hne₂ := finitePointFiberDegree_common_field_nonzero_transfer
      p hS hX hL s₁ s₂ r₁ r₂ hiso hzero₁
    exact finitePointFiberDegree_common_field_rank
      p hS hX hL s₁ s₂ r₁ r₂ hiso hzero₁ hne₂

end HodgeAtoms.Stack
