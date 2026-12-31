module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {Z X : StackOver S}

/-- Whiskering an equivariant square gives a commuting square over the outer group factor:
if `s` over `f` is `G`-equivariant for the action `a` on `X`, then `id_G × s` followed by
`id_G × f` equals `id_G × id_G × f` followed by the whiskered action `a.actWhisker`. -/
@[blueprint "HodgeAtoms.strictActionWhisker"]
theorem strictActionWhisker (f : StackOver.Hom Z X)
    (a : DmStackGroupAction (G := G) X.X X.toBase)
    (s : StackOver.Hom (groupSchemeActionProduct G Z) Z)
    (hs : s.left.vcomp f.left = (groupSchemeActionProductMap G f).left.vcomp a.smul) :
    (groupSchemeActionProductMap G s).left.vcomp (groupSchemeActionProductMap G f).left =
      (groupSchemeActionProductMap G (groupSchemeActionProductMap G f)).left.vcomp a.actWhisker := by
  have hf2 := (groupSchemeActionProductMap_projections G f).2
  have hs2 := (groupSchemeActionProductMap_projections G s).2
  have hg1 := (groupSchemeActionProductMap_projections G (groupSchemeActionProductMap G f)).1
  have hg2 := (groupSchemeActionProductMap_projections G (groupSchemeActionProductMap G f)).2
  apply equivariantLinearization_hbq_action_product_hom_ext
  · calc ((groupSchemeActionProductMap G s).left.vcomp
          (groupSchemeActionProductMap G f).left).vcomp (actFst (G := G) X.toBase)
        = (groupSchemeActionProductMap G s).left.vcomp
            ((groupSchemeActionProductMap G f).left.vcomp (actFst (G := G) X.toBase)) :=
          strongTrans_vcomp_assoc _ _ _
      _ = (groupSchemeActionProductMap G s).left.vcomp (actFst (G := G) Z.toBase) :=
          congrArg (Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProductMap G s).left)
            (groupSchemeActionProductMap_projections G f).1
      _ = actFst (G := G) (groupSchemeActionProduct G Z).toBase :=
          (groupSchemeActionProductMap_projections G s).1
      _ = (groupSchemeActionProductMap G (groupSchemeActionProductMap G f)).left.vcomp
            (actFst (G := G) (groupSchemeActionProduct G X).toBase) := hg1.symm
      _ = (groupSchemeActionProductMap G (groupSchemeActionProductMap G f)).left.vcomp
            (a.actWhisker.vcomp (actFst (G := G) X.toBase)) :=
          congrArg (Pseudofunctor.StrongTrans.vcomp
              (groupSchemeActionProductMap G (groupSchemeActionProductMap G f)).left)
            a.actWhisker_fst.symm
      _ = ((groupSchemeActionProductMap G (groupSchemeActionProductMap G f)).left.vcomp
            a.actWhisker).vcomp (actFst (G := G) X.toBase) :=
          (strongTrans_vcomp_assoc _ _ _).symm
  · calc ((groupSchemeActionProductMap G s).left.vcomp
          (groupSchemeActionProductMap G f).left).vcomp
          (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X.X, X.toBase⟩)
        = (groupSchemeActionProductMap G s).left.vcomp
            ((groupSchemeActionProductMap G f).left.vcomp
              (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X.X, X.toBase⟩)) :=
          strongTrans_vcomp_assoc _ _ _
      _ = (groupSchemeActionProductMap G s).left.vcomp
            ((groupSchemeActionProjectionPseudofunctor G Z).vcomp f.left) :=
          congrArg (Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProductMap G s).left) hf2
      _ = ((groupSchemeActionProductMap G s).left.vcomp
            (groupSchemeActionProjectionPseudofunctor G Z)).vcomp f.left :=
          (strongTrans_vcomp_assoc _ _ _).symm
      _ = ((groupSchemeActionProjectionPseudofunctor G (groupSchemeActionProduct G Z)).vcomp
            s.left).vcomp f.left :=
          congrArg (fun t => t.vcomp f.left) hs2
      _ = (groupSchemeActionProjectionPseudofunctor G (groupSchemeActionProduct G Z)).vcomp
            (s.left.vcomp f.left) :=
          strongTrans_vcomp_assoc _ _ _
      _ = (groupSchemeActionProjectionPseudofunctor G (groupSchemeActionProduct G Z)).vcomp
            ((groupSchemeActionProductMap G f).left.vcomp a.smul) :=
          congrArg (Pseudofunctor.StrongTrans.vcomp
            (groupSchemeActionProjectionPseudofunctor G (groupSchemeActionProduct G Z))) hs
      _ = ((groupSchemeActionProjectionPseudofunctor G (groupSchemeActionProduct G Z)).vcomp
            (groupSchemeActionProductMap G f).left).vcomp a.smul :=
          (strongTrans_vcomp_assoc _ _ _).symm
      _ = ((groupSchemeActionProductMap G (groupSchemeActionProductMap G f)).left.vcomp
            (groupSchemeActionProjectionPseudofunctor G (groupSchemeActionProduct G X))).vcomp
            a.smul :=
          congrArg (fun t => t.vcomp a.smul) hg2.symm
      _ = (groupSchemeActionProductMap G (groupSchemeActionProductMap G f)).left.vcomp
            ((groupSchemeActionProjectionPseudofunctor G (groupSchemeActionProduct G X)).vcomp
              a.smul) :=
          strongTrans_vcomp_assoc _ _ _
      _ = (groupSchemeActionProductMap G (groupSchemeActionProductMap G f)).left.vcomp
            (a.actWhisker.vcomp
              (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X.X, X.toBase⟩)) :=
          congrArg (Pseudofunctor.StrongTrans.vcomp
              (groupSchemeActionProductMap G (groupSchemeActionProductMap G f)).left)
            a.actWhisker_snd.symm
      _ = ((groupSchemeActionProductMap G (groupSchemeActionProductMap G f)).left.vcomp
            a.actWhisker).vcomp
            (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X.X, X.toBase⟩) :=
          (strongTrans_vcomp_assoc _ _ _).symm

end HodgeAtoms
