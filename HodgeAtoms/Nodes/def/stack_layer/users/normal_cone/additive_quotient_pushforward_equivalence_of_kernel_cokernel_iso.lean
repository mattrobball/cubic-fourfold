module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence_of_app_isEquivalence
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_equivalence

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [Abelian (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- A chosen quotient pushforward is an additive equivalence when its square
induces isomorphisms on kernels and cokernels. -/
@[blueprint "additive_quotient_pushforward_equivalence_of_kernel_cokernel_iso"]
theorem additiveQuotientPushforward_isEquivalence_of_kernel_cokernel_iso
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e)
    (hker : IsIso (Limits.kernel.map d.hom e.hom sq.left sq.right sq.w.symm))
    (hcoker : IsIso (Limits.cokernel.map d.hom e.hom sq.left sq.right sq.w))
    (g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e))
    (hg : IsAdditiveQuotientPushforward J sq g) :
    PicardStackDiagram.IsEquivalence g := by
  refine PicardStackDiagram.isEquivalence_of_app_isEquivalence g (fun X => ?_)
  have hg1 := congrArg (fun t => t.app X) hg.1
  rw [hg1]
  have hX : X = ⟨Opposite.op X.as.unop⟩ := rfl
  rw [hX, ((@Classical.choose _ _ (QuotientObject.exists_joint_monoidal_assignment (J := J)))
    d.hom e.hom).trans_app sq.left sq.right sq.w.symm X.as.unop]
  exact (twoTermQuasiIsomorphism_invariance_slice_equivalence
    sq.left sq.right sq.w.symm hker hcoker X.as.unop).1

end HodgeAtoms.Stack
