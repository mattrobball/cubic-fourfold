module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_point_trans_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_descends_scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite representation over a common field descends to a representation over the
field-valued point. -/
@[blueprint "finite_rep_descends_to_point"]
theorem finiteRep_descends_to_point
    {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (hS : IsAlgebraicStack S) (hX : IsAlgebraicStack X)
    {L : Scheme.{u}} (hL : IsSpecOfField L)
    (s : L ⟶ Spec (CommRingCat.of F))
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (x : X.toSchPseudofunctor.obj ⟨op L⟩)
    (hcompare : Nonempty (((r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s))) ≅ x))
    (hrep : ∃ (R : SpaceRep p (pointTrans X.toSchPseudofunctor L x))
      (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) ∧ Nonempty T) :
    ∃ (R' : SpaceRep p r) (T' : Scheme.{u}) (e' : yoneda.obj T' ≅ R'.space),
      IsFinite (yoneda.preimage (e'.hom ≫ R'.toBase)) ∧ Nonempty T' := by
  classical
  -- Step 1: transport the representation to the restriction of `r` along `s`.
  obtain ⟨R, T, e, hfin, hTne⟩ := spaceRep_pointTrans_iso p s r x hcompare hrep
  -- Step 2: descend the finite nonempty representation along the field extension.
  exact spaceRep_descends_schemeStackMap p hS hX hL s r ⟨R, T, e, hfin, hTne⟩

end HodgeAtoms.Stack
