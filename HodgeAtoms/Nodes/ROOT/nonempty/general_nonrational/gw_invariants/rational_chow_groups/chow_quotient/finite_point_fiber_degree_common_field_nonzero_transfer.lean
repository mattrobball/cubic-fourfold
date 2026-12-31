module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_common_field_common_fiber_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_nonzero_from_common_field_representation

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite scheme representation of one fibre forces such a representation of an isomorphic
fibre after passage to a common field. -/
@[blueprint "finite_point_fiber_degree_common_field_nonzero_transfer"]
theorem finitePointFiberDegree_common_field_nonzero_transfer
    {F₁ F₂ : Type u} [Field F₁] [Field F₂]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (hS : IsAlgebraicStack S) (hX : IsAlgebraicStack X)
    {L : Scheme.{u}} (hL : IsSpecOfField L)
    (s₁ : L ⟶ Spec (CommRingCat.of F₁)) (s₂ : L ⟶ Spec (CommRingCat.of F₂))
    (r₁ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₁))) X)
    (r₂ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₂))) X)
    (hiso : Nonempty (((r₁.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₁))) ≅
      ((r₂.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₂)))))
    (hne : finitePointFiberDegree p r₁ ≠ 0) :
    finitePointFiberDegree p r₂ ≠ 0 := by
  classical
  obtain ⟨R₁, T₁, e₁, hfinite₁, hnonempty₁⟩ :=
    exists_nonempty_finite_fiber_of_ne_zero p r₁ hne
  obtain ⟨R₂, T₂, e₂, hfinite₂, hnonempty₂⟩ :=
    finitePointFiberDegree_common_field_common_fiber_representation
      p hS hX hL s₁ s₂ r₁ r₂ hiso hne
  exact finitePointFiberDegree_nonzero_from_common_field_representation
    p hS hX hL s₂ r₂
    ((r₂.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₂)))
    ⟨Iso.refl _⟩ ⟨R₂, T₂, e₂, hfinite₂, hnonempty₂⟩

end HodgeAtoms.Stack
