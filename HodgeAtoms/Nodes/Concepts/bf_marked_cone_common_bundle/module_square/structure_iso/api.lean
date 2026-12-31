module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ringed_reindex
public section
open CategoryTheory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- A structure map given pointwise by two invertible changes of coordinates is invertible. -/
theorem markedNormalizedStructureIso
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}}
    (f : Sheaf.RingedToposMorphism R S) (F : D ⥤ C) [F.IsContinuous K J]
    (e : f.geometric.L ≅ F.sheafPushforwardContinuous (Type 1) K J)
    (a : F.op ⋙ R.obj ≅ S.obj)
    (h : ∀ V z, f.structureMap.hom.app V z =
      a.hom.app V ((e.hom.app ((sheafCompose J (forget CommRingCat.{1})).obj R)).hom.app V z)) :
    IsIso f.structureMap := by
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (sheafToPresheaf K CommRingCat.{1}) ?_ _
  change IsIso f.structureMap.hom
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro V
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (forget CommRingCat.{1}) ?_ _
  let A := (sheafCompose J (forget CommRingCat.{1})).obj R
  have he : (forget CommRingCat.{1}).map (f.structureMap.hom.app V) =
      (e.hom.app A).hom.app V ≫ (forget CommRingCat.{1}).map (a.hom.app V) := by
    ext z
    exact h V z
  rw [he]
  infer_instance
end HodgeAtoms.Stack
