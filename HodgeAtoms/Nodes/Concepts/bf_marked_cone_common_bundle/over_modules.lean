module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_transport
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ringed_reindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ring_equivalence
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.over_equivalence
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.over_module_iso
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
variable {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
open TauCeti.SheafOfModules (ringCatSheaf)
set_option backward.isDefEq.respectTransparency false in
theorem markedOverModules
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J] {x : D} {z : C}
    [(Over.post (X := x) F).IsEquivalence]
    [(Over.post (X := x) F).IsDenseSubsite (K.over x) (J.over (F.obj x))]
    [(J.over z).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(K.over x).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    (j : F.obj x ≅ z) (R : Sheaf J CommRingCat.{1}) (S : Sheaf K CommRingCat.{1})
    (a : F.op ⋙ R.obj ≅ S.obj) :
    let T := Over.post (X := x) F ⋙ Over.map j.hom
    let b : T.op ⋙ (R.over z).obj ≅ (S.over x).obj := Functor.isoWhiskerLeft (Over.forget x).op a
    let L := SheafOfModules.pushforward.{1} (F := F) (R := ringCatSheaf R) (S := ringCatSheaf S)
      ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩
    let G := SheafOfModules.pushforward.{1} (F := T) (R := ringCatSheaf (R.over z))
      (S := ringCatSheaf (S.over x)) ⟨Functor.whiskerRight b.inv (forget₂ CommRingCat RingCat.{1})⟩
    T.IsEquivalence ∧ T.IsDenseSubsite (K.over x) (J.over z) ∧ T.IsCocontinuous (K.over x) (J.over z) ∧
    G.IsEquivalence ∧
    ∃ i : L ⋙ SheafOfModules.overFunctor (ringCatSheaf S) x ≅
      SheafOfModules.overFunctor (ringCatSheaf R) z ⋙ G,
      ∀ M (V : Over x) m, (i.hom.app M).val.app (op V) m = m := by
  intro T b L G
  obtain ⟨ht,hd,hc⟩ := markedOverEquivalence (J := J) (K := K) F j
  refine ⟨ht,hd,hc,?_,?_⟩
  · exact markedRingEquivalence T (ringCatSheaf (R.over z)) (ringCatSheaf (S.over x))
      (Functor.isoWhiskerRight b.symm (forget₂ CommRingCat RingCat.{1}))
  · exact markedOverModuleIso F j (ringCatSheaf R) (ringCatSheaf S)
      (Functor.isoWhiskerRight a.symm (forget₂ CommRingCat RingCat.{1}))
end HodgeAtoms.Stack
