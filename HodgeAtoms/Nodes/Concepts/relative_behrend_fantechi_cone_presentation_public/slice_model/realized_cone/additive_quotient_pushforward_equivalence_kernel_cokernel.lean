module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence_of_app_isEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_equivalence

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe u v w

set_option linter.style.haveILetI false

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [Abelian (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The chosen additive quotient pushforward along an arrow map whose induced maps on kernels
and cokernels are isomorphisms is an additive equivalence of Picard stack diagrams. -/
theorem additiveQuotientPushforward_isEquivalence_of_kernel_cokernel_iso_chosen
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e)
    (hker : IsIso (Limits.kernel.map d.hom e.hom sq.left sq.right sq.w.symm))
    (hcoker : IsIso (Limits.cokernel.map d.hom e.hom sq.left sq.right sq.w)) :
    PicardStackDiagram.IsEquivalence (additiveQuotientPushforward J sq) := by
  let g := additiveQuotientPushforward J sq
  have hg : IsAdditiveQuotientPushforward J sq g :=
    additiveQuotientPushforward_spec J sq
  refine PicardStackDiagram.isEquivalence_of_app_isEquivalence g (fun X => ?_)
  have hg1 := congrArg (fun t => t.app X) hg.1
  rw [hg1]
  have hX : X = ⟨Opposite.op X.as.unop⟩ := rfl
  rw [hX, ((@Classical.choose _ _ (QuotientObject.exists_joint_monoidal_assignment (J := J)))
    d.hom e.hom).trans_app sq.left sq.right sq.w.symm X.as.unop]
  exact (twoTermQuasiIsomorphism_invariance_slice_equivalence
    sq.left sq.right sq.w.symm hker hcoker X.as.unop).1

end HodgeAtoms.Stack
