module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_descends_scheme_stack_map_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_descends_scheme_stack_map_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite nonempty representation over the common-field point descends to a finite nonempty
representation over the original field-valued point. -/
@[blueprint "space_rep_descends_scheme_stack_map"]
theorem spaceRep_descends_schemeStackMap
    {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (hS : IsAlgebraicStack S) (hX : IsAlgebraicStack X)
    {L : Scheme.{u}} (hL : IsSpecOfField L)
    (s : L ⟶ Spec (CommRingCat.of F))
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (hrep : ∃ (R : SpaceRep p ((_root_.HodgeAtoms.schemeStackMap s).vcomp r))
      (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) ∧ Nonempty T) :
    ∃ (R' : SpaceRep p r) (T' : Scheme.{u}) (e' : yoneda.obj T' ≅ R'.space),
      IsFinite (yoneda.preimage (e'.hom ≫ R'.toBase)) ∧ Nonempty T' := by
  classical
  obtain ⟨R, T, e, hfinite, hnonempty⟩ := hrep
  obtain ⟨R'⟩ :=
    spaceRep_descends_schemeStackMap_rep p hS hX hL s r R
  obtain ⟨T', e', hfinite', hnonempty'⟩ :=
    spaceRep_descends_schemeStackMap_finite p hL s r R' R T e hfinite hnonempty
  exact ⟨R', T', e', hfinite', hnonempty'⟩

end HodgeAtoms.Stack
