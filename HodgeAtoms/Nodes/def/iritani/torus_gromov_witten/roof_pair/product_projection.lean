module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.evaluation_lift
public import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.def.chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

set_option backward.isDefEq.respectTransparency false

/-- Identify the iterated product projection over the given stack. -/
theorem torusProductProjection_equiv (U V : Over S) [GrpObj U] [GrpObj V]
    (p q : V.left ⟶ U.left) (sq : IsPullback p q U.hom U.hom)
    (hp : p ≫ U.hom = V.hom) (X : StackOver S) :
    let Y := groupSchemeActionProduct U X
    let Z := groupSchemeActionProduct U Y
    let W := groupSchemeActionProduct V X
    let a : StackOver.Hom Y X := Over.homMk (groupSchemeActionProjectionPseudofunctor U X) rfl
    let b : StackOver.Hom Z Y := Over.homMk (groupSchemeActionProjectionPseudofunctor U Y) rfl
    let c : StackOver.Hom W X := Over.homMk (groupSchemeActionProjectionPseudofunctor V X) rfl
    ∃ e : StackOver.Hom Z W, e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e.left.vcomp c.left) (b.left.vcomp a.left)) := by
  intro Y Z W a b c
  let s : U ⟶ Over.mk (𝟙 S) := Over.homMk U.hom (Category.comp_id _)
  let l : V ⟶ U := Over.homMk p hp
  let r : V ⟶ U := Over.homMk q (sq.w.symm.trans hp)
  have ha : IsTwoCartesian a.left (actFst (G := U) X.toBase) X.toBase (schemeStackMap U.hom) :=
    isTwoCartesian_groupSchemeActionProjection
  have hb : IsTwoCartesian b.left (actFst (G := U) Y.toBase) Y.toBase (schemeStackMap U.hom) :=
    isTwoCartesian_groupSchemeActionProjection
  have hc : IsTwoCartesian c.left (actFst (G := V) X.toBase) X.toBase (schemeStackMap V.hom) :=
    isTwoCartesian_groupSchemeActionProjection
  have h : (actFst (G := U) X.toBase).vcomp (schemeStackMap U.hom) = Y.toBase :=
    (HodgeAtoms.hom_schemeStack_eq_of_iso ha.twoCell.some).symm
  let t : StackOver.Hom Y (Rep U) := Over.homMk (actFst (G := U) X.toBase) h
  obtain ⟨w, _, _, hw⟩ := mixedEvaluationLift l r s s sq b t
    (actFst (G := U) Y.toBase) Y.toBase h hb
  let ba : StackOver.Hom Z X :=
    Over.homMk (b.left ≫ a.left) (by rw [Category.assoc, Over.w a, Over.w b])
  have ho : IsTwoCartesian ba.left w.left X.toBase (schemeStackMap V.hom) :=
    isTwoCartesian_paste_left ha hw rfl (by
      change schemeStackMap V.hom = (schemeStackMap p).vcomp (schemeStackMap U.hom)
      rw [← schemeStackMap_comp_eq,hp])
  obtain ⟨e,he,⟨i,hi⟩,_⟩ := exists_equiv_over_of_isTwoCartesian w.left ba
    (actFst (G := V) X.toBase) c (isTwoCartesian_swap ho) (isTwoCartesian_swap hc)
  exact ⟨e, he, ⟨Pseudofunctor.StrongTrans.isoMk (fun T => asIso (i.app T))
    (fun f => i.naturality f)⟩⟩

end HodgeAtoms.Stack
