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
theorem markedSectionTransportApply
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
    let r := SheafOfModules.overFunctor.{1} (ringCatSheaf R) z
    let s := SheafOfModules.overFunctor.{1} (ringCatSheaf S) x
    ∀ i : L ⋙ s ≅ r ⋙ G,
      (∀ M (V : Over x) m, (i.hom.app M).val.app (op V) m = m) →
    ∀ {X : SheafOfModules.{1} (ringCatSheaf R)} {Y : SheafOfModules.{1} (ringCatSheaf S)}
      {A : SheafOfModules.{1} (ringCatSheaf (R.over z))}
      {B : SheafOfModules.{1} (ringCatSheaf (S.over x))}
      (u : A ⟶ r.obj X) (v : B ⟶ s.obj Y) (m : G.obj A ⟶ B) (t : L.obj X ⟶ Y),
      G.map u ≫ i.inv.app X ≫ s.map t = m ≫ v →
      ∀ (V : Over x) (ξ : A.val.obj (op (T.obj V))),
        t.val.app (op V.left) (u.val.app (op (T.obj V)) ξ) =
          v.val.app (op V) (m.val.app (op V) ξ) := by
  intro T b L G r s i hi X Y A B u v m t h V ξ
  have hinv : ∀ y, (i.inv.app X).val.app (op V) y = y := by
    intro y
    have eq := congrArg (fun f => f.val.app (op V) y) (i.inv_hom_id_app X)
    exact (hi X V _).symm.trans eq
  have eq := congrArg (fun f => f.val.app (op V) ξ) h
  change t.val.app (op V.left) ((i.inv.app X).val.app (op V) _) = _ at eq
  rw [hinv] at eq
  exact eq

end HodgeAtoms.Stack
