module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_closed_substack_inclusion.spaceRep_closedSubstack_inclusion

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A field fibre over a closed substack has the same finite degree after composing the map
and the field point with the closed-substack inclusion. -/
@[blueprint "stack_finite_fiber_degree_closed_substack_inclusion"]
theorem finitePointFiberDegree_closedSubstack_inclusion {B : Scheme.{u}}
    {X : StackOver B} (V : ClosedSubstack X.X)
    {S : StackOver B}
    (q : StackOver.Hom S (ClosedSubstack.toStackOver X V))
    {F : Type u} [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.toStack) :
    finitePointFiberDegree q.left rV =
      finitePointFiberDegree
        (q.left.vcomp (V.inclusionOver X).left)
        (rV.vcomp (V.inclusionOver X).left) := by
  classical
  let p := q.left
  let t := rV
  let p' := q.left.vcomp (V.inclusionOver X).left
  let t' := rV.vcomp (V.inclusionOver X).left
  change finitePointFiberDegree p t = finitePointFiberDegree p' t'
  obtain ⟨hForward, hBackward⟩ := spaceRep_closedSubstack_inclusion V q rV
  by_cases hleft : ∃ (R : SpaceRep p t) (T : Scheme.{u})
      (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase))
  · rcases hleft with ⟨R, T, e, hfin⟩
    obtain ⟨R', α, hα⟩ := hForward R
    let e' : yoneda.obj T ≅ R'.space := e ≪≫ α.symm
    have he : e'.hom ≫ R'.toBase = e.hom ≫ R.toBase := by
      simp [e', Category.assoc, hα]
    have hfin' : IsFinite (yoneda.preimage (e'.hom ≫ R'.toBase)) := by
      rw [he]
      exact hfin
    rw [finitePointFiberDegree_eq_of_finiteSpaceRep p t R T e hfin,
      finitePointFiberDegree_eq_of_finiteSpaceRep p' t' R' T e' hfin']
    have hmap : yoneda.preimage (e'.hom ≫ R'.toBase) =
        yoneda.preimage (e.hom ≫ R.toBase) := congrArg yoneda.preimage he
    rw [hmap]
  · have hright : ¬ ∃ (R' : SpaceRep p' t') (T : Scheme.{u})
        (e' : yoneda.obj T ≅ R'.space),
        IsFinite (yoneda.preimage (e'.hom ≫ R'.toBase)) := by
      intro hright
      rcases hright with ⟨R', T, e', hfin'⟩
      obtain ⟨R, α, hα⟩ := hBackward R'
      let e : yoneda.obj T ≅ R.space := e' ≪≫ α.symm
      have he : e.hom ≫ R.toBase = e'.hom ≫ R'.toBase := by
        simp [e, Category.assoc, hα]
      have hfin : IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := by
        rw [he]
        exact hfin'
      exact hleft ⟨R, T, e, hfin⟩
    rw [finitePointFiberDegree_eq_choice p t,
      finitePointFiberDegree_eq_choice p' t']
    simp [hleft, hright]

end HodgeAtoms.Stack
