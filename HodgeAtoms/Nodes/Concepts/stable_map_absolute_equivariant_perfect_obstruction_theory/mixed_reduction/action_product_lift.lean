module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem curveActionProductLift {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {W M : StackOver S} {D : StackInGroupoids.{0}} {π : StackInGroupoids.Hom W.X M.X}
    {aW : DmStackGroupAction (G := G) W.X W.toBase}
    {aM : DmStackGroupAction (G := G) M.X M.toBase}
    (m : EquivariantDmStackMorphism W.X M.X W.toBase M.toBase π aW aM)
    (u : StackInGroupoids.Hom D W.X) (v : StackInGroupoids.Hom D (groupSchemeActionProduct G M).X)
    (hb : π.vcomp M.toBase = W.toBase)
    (he : u.vcomp π = v.vcomp (groupSchemeActionProjectionPseudofunctor G M)) :
    ∃ w : StackInGroupoids.Hom D (groupSchemeActionProduct G W).X,
      w.vcomp (groupSchemeActionProjectionPseudofunctor G W) = u ∧ w.vcomp m.onProduct = v := by
  let t := v.vcomp (actFst (G := G) M.toBase)
  have h : t.vcomp (groupToBase (G := G)) = u.vcomp W.toBase := by
    rw [← hb, ← strongTrans_vcomp_assoc, he]
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom ((v.app ⟨Opposite.op V⟩).toFunctor.obj x).iso.hom
  let w : StackInGroupoids.Hom D (groupSchemeActionProduct G W).X :=
    schemeStackPullbackPair (f := groupToBase (G := G)) (g := W.toBase) t u h
  have hw : w.vcomp (groupSchemeActionProjectionPseudofunctor G W) = u :=
    schemeStackPullbackPair_snd _ _ h
  refine ⟨w, hw, ?_⟩
  apply equivariantLinearization_hbq_action_product_hom_ext (G := G) (X := M.X) (toBase := M.toBase)
  · rw [strongTrans_vcomp_assoc, m.onProduct_fst]
    exact schemeStackPullbackPair_fst _ _ h
  · rw [strongTrans_vcomp_assoc, m.onProduct_snd, ← strongTrans_vcomp_assoc, hw, he]

end HodgeAtoms.Stack
