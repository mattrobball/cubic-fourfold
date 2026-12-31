module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.group_points
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "Y(" X ")" => StackOver.ofSlice (X).val (X).property.1 (X).property.2
variable {S : Scheme.{0}} {G : Grp (Over S)}

/-- The product map preserves the group label over the same test. -/
theorem strictGroupLabelProduct {Z X : FppfSliceStack S}
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (a : D.action ⟶ A.action)
    (U : Scheme.{0}) (z : (groupSchemeActionProduct G.X (Y(Z))).X.toSchPseudofunctor.obj ⟨op U⟩) :
    let i := coherentActionUnderlyingMap G Z D X A a
    let w := ((groupSchemeActionProductMap G.X i).left.app ⟨op U⟩).toFunctor.obj z
    w.snd.1.base = z.snd.1.base ∧
    HEq (singleObjSectionLabel (P := yonedaGrp.obj G) (op w.snd.1.base)
      (sliceExtensionActionGroupPoint X.property.1 X.property.2 U w))
      (singleObjSectionLabel (P := yonedaGrp.obj G) (op z.snd.1.base)
        (sliceExtensionActionGroupPoint Z.property.1 Z.property.2 U z)) := by
  -- Base equality: second projection, then the slice-map formula on a strict presentation.
  have hb :
      (((groupSchemeActionProductMap G.X (coherentActionUnderlyingMap G Z D X A a)).left.app
        ⟨op U⟩).toFunctor.obj z).snd.1.base = z.snd.1.base := by
    have hb0 :
        (((groupSchemeActionProductMap G.X (coherentActionUnderlyingMap G Z D X A a)).left.app
          ⟨op U⟩).toFunctor.obj z).snd.1.base =
          (((coherentActionUnderlyingMap G Z D X A a).left.app ⟨op U⟩).toFunctor.obj
            z.snd).1.base :=
      congrArg (fun k => ((k.app ⟨op U⟩).toFunctor.obj z).1.base)
        (groupSchemeActionProductMap_projections G.X
          (coherentActionUnderlyingMap G Z D X A a)).2
    rw [hb0]
    have hmk : z.snd = SliceExtension.mk (SliceExtension.g z.snd)
        ((SliceExtension.base_eq z.snd).symm ▸ z.snd.1.fiber) :=
      (SliceExtension.mk_eta z.snd).symm
    rw [hmk, coherentActionUnderlyingMap_eq, StackOver.ofSliceMap_app_mk]
    simp only [SliceExtension.base_eq, SliceExtension.mk_g]
  -- Label equality: dependent congruence on the label constructor over the base equality.
  have hlabel : ∀ {b b' : Over S} (h : b = b')
      {g : (yonedaGrp.obj G).obj (op b)} {g' : (yonedaGrp.obj G).obj (op b')},
      HEq g g' → HEq (singleObjSectionLabel (P := yonedaGrp.obj G) (op b) g)
        (singleObjSectionLabel (P := yonedaGrp.obj G) (op b') g') := by
    intro b b' h g g' hg
    subst h
    exact heq_of_eq (congrArg (singleObjSectionLabel (P := yonedaGrp.obj G) (op b))
      (eq_of_heq hg))
  exact ⟨hb, hlabel hb (sliceExtensionActionGroupPoint_productMap_heq
    (coherentActionUnderlyingMap G Z D X A a) z hb)⟩

end HodgeAtoms
