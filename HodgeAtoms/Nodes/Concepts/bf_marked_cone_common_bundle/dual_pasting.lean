module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.module_square
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
public section
set_option autoImplicit false
open CategoryTheory MonoidalCategory MonoidalClosed
namespace HodgeAtoms.Stack

/-- The dual comparisons attached to two paths around a monoidal
square agree when the underlying maps agree around that square. -/
theorem markedDualPasting {C D D' E : Type*} [Category* C] [Category* D]
    [Category* D'] [Category* E] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory D']
    [MonoidalCategory E] [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed D']
    [MonoidalClosed E] (F : C ⥤ D) (F' : D ⥤ E) (G : C ⥤ D') (G' : D' ⥤ E)
    [F.Monoidal] [F'.Monoidal] [G.Monoidal] [G'.Monoidal]
    (i : F ⋙ F' ≅ G ⋙ G') (hi : NatTrans.IsMonoidal i.hom)
    {X : C} {Y : D} {Z : D'} {W : E}
    (h : Y ⟶ F.obj X) (k : Z ⟶ G.obj X) (b : W ⟶ F'.obj Y) (l : W ⟶ G'.obj Z)
    (hs : b ≫ F'.map h ≫ i.hom.app X = l ≫ G'.map k) :
    F'.map (monoidalInternalDualComparison F X ≫ (pre h).app (𝟙_ _)) ≫
        monoidalInternalDualComparison F' Y ≫ (pre b).app (𝟙_ _) =
      i.hom.app ((ihom X).obj (𝟙_ C)) ≫
        G'.map (monoidalInternalDualComparison G X ≫ (pre k).app (𝟙_ _)) ≫
          monoidalInternalDualComparison G' Z ≫ (pre l).app (𝟙_ _) := by
  have sq := monoidalInternalDualComparison_square F F' G G' (G ⋙ G') i (Iso.refl _) hi
    (inferInstanceAs (NatTrans.IsMonoidal (𝟙 (G ⋙ G')))) X
  simp only [Iso.refl_inv, NatTrans.id_app, Category.comp_id] at sq
  have hp := congrArg (fun t => (pre t).app (𝟙_ E)) hs
  simp only [pre_map, NatTrans.comp_app, Category.assoc] at hp
  rw [F'.map_comp, G'.map_comp, Category.assoc, Category.assoc (G'.map _),
    ← Category.assoc (F'.map ((pre h).app _)), ← monoidalInternalDualComparison_naturality,
    ← Category.assoc (G'.map ((pre k).app _)), ← monoidalInternalDualComparison_naturality]
  simp only [Category.assoc]
  rw [← Category.assoc (F'.map _), sq]
  simp only [Category.assoc, hp]

end HodgeAtoms.Stack
