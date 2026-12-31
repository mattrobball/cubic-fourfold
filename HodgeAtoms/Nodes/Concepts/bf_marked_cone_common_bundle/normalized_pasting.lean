module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_pasting
public section
set_option autoImplicit false
open CategoryTheory MonoidalCategory MonoidalClosed
namespace HodgeAtoms.Stack

/-- A compatible change of the four functors in a square preserves
commutativity on objects. -/
theorem markedSquareChange {C D D' E : Type*} [Category* C] [Category* D]
    [Category* D'] [Category* E] {F f : C ⥤ D} {F' f' : D ⥤ E} {G g : C ⥤ D'} {G' g' : D' ⥤ E}
    (a : F ≅ f) (a' : F' ≅ f') (d : G ≅ g) (d' : G' ≅ g')
    {X : C} {Y : D} {Z : D'} {W : E}
    (i : F'.obj (F.obj X) ⟶ G'.obj (G.obj X)) (j : f'.obj (f.obj X) ⟶ g'.obj (g.obj X))
    (hi : f'.map (a.inv.app X) ≫ a'.inv.app (F.obj X) ≫ i =
      j ≫ g'.map (d.inv.app X) ≫ d'.inv.app (G.obj X))
    (u : F.obj X ⟶ Y) (v : F'.obj Y ⟶ W) (r : G.obj X ⟶ Z) (s : G'.obj Z ⟶ W)
    (hs : F'.map u ≫ v = i ≫ G'.map r ≫ s) :
    f'.map (a.inv.app X ≫ u) ≫ a'.inv.app Y ≫ v =
      j ≫ g'.map (d.inv.app X ≫ r) ≫ d'.inv.app Z ≫ s := by
  rw [f'.map_comp, g'.map_comp, Category.assoc, Category.assoc (g'.map _),
    a'.inv.naturality_assoc, d'.inv.naturality_assoc, hs, reassoc_of% hi]

/-- In a normalized monoidal square the dual comparison descends along
the two restriction isomorphisms in the reverse direction. -/
theorem markedNormalizedPasting {C D D' E : Type*} [Category* C] [Category* D]
    [Category* D'] [Category* E] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory D']
    [MonoidalCategory E] [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed D']
    [MonoidalClosed E] (F : C ⥤ D) (F' : D ⥤ E) (G : C ⥤ D') (G' : D' ⥤ E)
    [F.Monoidal] [F'.Monoidal] [G.Monoidal] [G'.Monoidal]
    (i : F ⋙ F' ≅ G ⋙ G') (hi : NatTrans.IsMonoidal i.hom)
    {f : C ⥤ D} {f' : D ⥤ E} {g : C ⥤ D'} {g' : D' ⥤ E}
    (a : F ≅ f) (a' : F' ≅ f') (d : G ≅ g) (d' : G' ≅ g')
    (j : f ⋙ f' ≅ g ⋙ g')
    (hj : ∀ X, f'.map (a.inv.app X) ≫ a'.inv.app (F.obj X) ≫ i.hom.app X =
      j.hom.app X ≫ g'.map (d.inv.app X) ≫ d'.inv.app (G.obj X))
    {X : C} {Y : D} {Z : D'} {W : E}
    (h : Y ⟶ F.obj X) (k : Z ⟶ G.obj X) (b : W ⟶ F'.obj Y) (l : W ⟶ G'.obj Z)
    (hs : b ≫ F'.map h ≫ i.hom.app X = l ≫ G'.map k)
    (u : (ihom Y).obj (𝟙_ D) ≅ f.obj ((ihom X).obj (𝟙_ C)))
    (s : (ihom W).obj (𝟙_ E) ≅ g'.obj ((ihom Z).obj (𝟙_ D')))
    (hu : u.inv = a.inv.app _ ≫ monoidalInternalDualComparison F X ≫ (pre h).app (𝟙_ _))
    (ht : s.inv = d'.inv.app _ ≫ monoidalInternalDualComparison G' Z ≫ (pre l).app (𝟙_ _)) :
    (a'.inv.app _ ≫ monoidalInternalDualComparison F' Y ≫ (pre b).app (𝟙_ _)) ≫ s.hom =
      f'.map u.hom ≫ j.hom.app _ ≫
        g'.map (d.inv.app _ ≫ monoidalInternalDualComparison G X ≫ (pre k).app (𝟙_ _)) := by
  have H := markedSquareChange a a' d d' _ _ (hj _) _ _ _ _
    (markedDualPasting F F' G G' i hi h k b l hs)
  rw [← hu, ← ht] at H
  rw [← cancel_epi (f'.map u.inv), ← Category.assoc, H, Category.assoc, Category.assoc,
    s.inv_hom_id, Category.comp_id, ← Category.assoc (f'.map u.inv), ← f'.map_comp, u.inv_hom_id,
    f'.map_id, Category.id_comp]

end HodgeAtoms.Stack
