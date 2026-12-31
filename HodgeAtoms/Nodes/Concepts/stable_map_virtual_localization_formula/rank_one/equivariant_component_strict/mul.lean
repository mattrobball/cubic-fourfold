module
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {Z X : StackOver S}

/-- Multiplication and reassociation commute with the map on triple products. -/
theorem strictActionMulLaw (f : StackOver.Hom Z X)
    (b : DmStackGroupAction (G := G) Z.X Z.toBase)
    (a : DmStackGroupAction (G := G) X.X X.toBase) :
    ∃ t : StackInGroupoids.Hom (tripDom (G := G) Z.toBase) (tripDom (G := G) X.toBase),
      b.mulWhisker.vcomp (groupSchemeActionProductMap G f).left = t.vcomp a.mulWhisker ∧
      b.assoc.vcomp (groupSchemeActionProductMap G (groupSchemeActionProductMap G f)).left =
        t.vcomp a.assoc := by
  let tZ : StackInGroupoids.Hom (tripDom (G := G) Z.toBase) (gSq (G := G)) :=
    tripFst (G := G) Z.toBase
  let sZ : StackInGroupoids.Hom (tripDom (G := G) Z.toBase) Z.X :=
    TauCeti.Stack.twoFiberProduct.snd.{0 + 1, 0} (gSqToS (G := G)) Z.toBase
  let tX : StackInGroupoids.Hom (tripDom (G := G) X.toBase) (gSq (G := G)) :=
    tripFst (G := G) X.toBase
  let sX : StackInGroupoids.Hom (tripDom (G := G) X.toBase) X.X :=
    TauCeti.Stack.twoFiberProduct.snd.{0 + 1, 0} (gSqToS (G := G)) X.toBase
  let prZ : StackInGroupoids.Hom (groupSchemeActionProduct G Z).X Z.X :=
    groupSchemeActionProjectionPseudofunctor G Z
  let prX : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X :=
    groupSchemeActionProjectionPseudofunctor G X
  let nZ : StackInGroupoids.Hom (tripDom (G := G) Z.toBase)
      (groupSchemeActionProduct G Z).X :=
    b.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{0 + 1, 0} (groupToBase (G := G))
      (groupSchemeActionProduct G Z).toBase
  let nX : StackInGroupoids.Hom (tripDom (G := G) X.toBase)
      (groupSchemeActionProduct G X).X :=
    a.assoc ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{0 + 1, 0} (groupToBase (G := G))
      (groupSchemeActionProduct G X).toBase
  have h0 : tZ ≫ₛ gSqToS (G := G) = (sZ ≫ₛ f.left) ≫ₛ X.toBase := by
    refine Eq.trans ?_
      ((strongTrans_vcomp_assoc _ _ _).trans (congrArg (sZ ≫ₛ ·) f.w)).symm
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  let t : StackInGroupoids.Hom (tripDom (G := G) Z.toBase) (tripDom (G := G) X.toBase) :=
    schemeStackPullbackPair (f := gSqToS (G := G)) (g := X.toBase) tZ (sZ ≫ₛ f.left) h0
  have ht : t ≫ₛ tX = tZ := schemeStackPullbackPair_fst _ _ h0
  have hs : t ≫ₛ sX = sZ ≫ₛ f.left := schemeStackPullbackPair_snd _ _ h0
  have hmul : b.mulStack = a.mulStack := by
    apply strongTrans_eq_of_pt (P := yoneda.obj G.left)
    intro V x
    exact (dmStackGroupAction_mulStack_point b _ x).trans
      (dmStackGroupAction_mulStack_point a _ x).symm
  have fstZ : ∀ {W : StackInGroupoids.{0}}
      (c : StackInGroupoids.Hom W (groupSchemeActionProduct G Z).X),
      (c ≫ₛ (groupSchemeActionProductMap G f).left) ≫ₛ actFst (G := G) X.toBase =
        c ≫ₛ actFst (G := G) Z.toBase := fun c =>
    (strongTrans_vcomp_assoc _ _ _).trans
      (congrArg (c ≫ₛ ·) (groupSchemeActionProductMap_projections G f).1)
  have sndZ : ∀ {W : StackInGroupoids.{0}}
      (c : StackInGroupoids.Hom W (groupSchemeActionProduct G Z).X),
      (c ≫ₛ (groupSchemeActionProductMap G f).left) ≫ₛ prX =
        (c ≫ₛ prZ) ≫ₛ f.left := fun c =>
    (strongTrans_vcomp_assoc _ _ _).trans
      ((congrArg (c ≫ₛ ·) (groupSchemeActionProductMap_projections G f).2).trans
        (strongTrans_vcomp_assoc _ _ _).symm)
  have hn : nZ ≫ₛ (groupSchemeActionProductMap G f).left = t ≫ₛ nX := by
    apply equivariantLinearization_hbq_action_product_hom_ext
    · refine (fstZ _).trans (b.assoc_snd_fst.trans ?_)
      refine Eq.trans ?_ ((strongTrans_vcomp_assoc _ _ _).trans
        (congrArg (t ≫ₛ ·) a.assoc_snd_fst)).symm
      exact (congrArg (· ≫ₛ gSqSnd (G := G)) ht.symm).trans (strongTrans_vcomp_assoc _ _ _)
    · refine (sndZ _).trans ((congrArg (· ≫ₛ f.left) b.assoc_snd_snd).trans ?_)
      exact hs.symm.trans ((strongTrans_vcomp_assoc _ _ _).trans
        (congrArg (t ≫ₛ ·) a.assoc_snd_snd)).symm
  refine ⟨t, ?_, ?_⟩
  · apply equivariantLinearization_hbq_action_product_hom_ext
    · refine (fstZ _).trans (b.mulWhisker_fst.trans ?_)
      refine Eq.trans ?_ ((strongTrans_vcomp_assoc _ _ _).trans
        (congrArg (t ≫ₛ ·) a.mulWhisker_fst)).symm
      refine Eq.trans ?_ (strongTrans_vcomp_assoc _ _ _)
      exact (congrArg (tZ ≫ₛ ·) hmul).trans (congrArg (· ≫ₛ a.mulStack) ht.symm)
    · refine (sndZ _).trans ((congrArg (· ≫ₛ f.left) b.mulWhisker_snd).trans ?_)
      exact hs.symm.trans ((strongTrans_vcomp_assoc _ _ _).trans
        (congrArg (t ≫ₛ ·) a.mulWhisker_snd)).symm
  · apply equivariantLinearization_hbq_action_product_hom_ext
    · refine ((strongTrans_vcomp_assoc _ _ _).trans
        (congrArg (b.assoc ≫ₛ ·)
          (groupSchemeActionProductMap_projections G
            (groupSchemeActionProductMap G f)).1)).trans (b.assoc_fst.trans ?_)
      refine Eq.trans ?_ ((strongTrans_vcomp_assoc _ _ _).trans
        (congrArg (t ≫ₛ ·) a.assoc_fst)).symm
      exact (congrArg (· ≫ₛ gSqFst (G := G)) ht.symm).trans (strongTrans_vcomp_assoc _ _ _)
    · refine ((strongTrans_vcomp_assoc _ _ _).trans
        (congrArg (b.assoc ≫ₛ ·)
          (groupSchemeActionProductMap_projections G
            (groupSchemeActionProductMap G f)).2)).trans ?_
      refine ((strongTrans_vcomp_assoc _ _ _).symm.trans hn).trans ?_
      exact (strongTrans_vcomp_assoc _ _ _).symm

end HodgeAtoms
