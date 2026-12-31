module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_point_trans_base_change_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.nonempty_finite_scheme_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

/-! # Base-changing a fibre representation to a common-field point -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite nonempty fibre representation over a field-valued point base-changes along a
morphism from a common-field scheme to a representation of the fibre over the induced
common-field point. -/
@[blueprint "space_rep_point_trans_base_change"]
theorem spaceRep_pointTrans_baseChange
    {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    {L : Scheme.{u}} (hL : IsSpecOfField L)
    (s : L ⟶ Spec (CommRingCat.of F))
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (hrep : ∃ (R : SpaceRep p r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) ∧ Nonempty T) :
    ∃ (R' : SpaceRep p (pointTrans X.toSchPseudofunctor L
        ((r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s)))))
      (T' : Scheme.{u}) (e' : yoneda.obj T' ≅ R'.space),
      IsFinite (yoneda.preimage (e'.hom ≫ R'.toBase)) ∧ Nonempty T' := by
  classical
  obtain ⟨R, T, e, hfinite, hnonempty⟩ := hrep
  obtain ⟨R', e', hfinite', hproj'⟩ :=
    spaceRep_pointTrans_baseChange_rep p s r R T e hfinite
  let T' := CategoryTheory.Limits.pullback (C := Scheme.{u})
    (yoneda.preimage (e.hom ≫ R.toBase)) s
  have hnonempty' : Nonempty T' :=
    nonempty_finite_scheme_base_change hL s (yoneda.preimage (e.hom ≫ R.toBase)) hnonempty
  exact ⟨R', T', e', hfinite', hnonempty'⟩

end HodgeAtoms.Stack
