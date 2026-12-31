module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_point_trans_base_change
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.space_rep_of_modification
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_modification_of_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite nonempty fibre representation transfers to the common-field fibre over an
isomorphic point. -/
@[blueprint "finite_point_fiber_degree_common_field_common_fiber_representation"]
theorem finitePointFiberDegree_common_field_common_fiber_representation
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
    ∃ (R : SpaceRep p (pointTrans X.toSchPseudofunctor L
        ((r₂.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₂)))))
      (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) ∧ Nonempty T := by
  classical
  set x₁ : X.toSchPseudofunctor.obj ⟨op L⟩ :=
    (r₁.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₁))
  set x₂ : X.toSchPseudofunctor.obj ⟨op L⟩ :=
    (r₂.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₂))
  obtain ⟨i⟩ := hiso
  obtain ⟨R₁, T₁, e₁, hfin₁, hne₁⟩ := exists_nonempty_finite_fiber_of_ne_zero p r₁ hne
  obtain ⟨R', T', e', hfin', hne'⟩ :=
    spaceRep_pointTrans_baseChange p hL s₁ r₁ ⟨R₁, T₁, e₁, hfin₁, hne₁⟩
  obtain ⟨m⟩ := exists_pointTrans_modification X.toSchPseudofunctor L i.symm.hom
  obtain ⟨R₂', ei, htb⟩ :=
    spaceRep_of_modification (G := X.toSchPseudofunctor) (fun T => X.isGroupoid T) m R'
  refine ⟨R₂', T', e' ≪≫ ei.symm, ?_, hne'⟩
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [htb, Category.assoc, Iso.inv_hom_id_assoc]
  exact hfin'

end HodgeAtoms.Stack
