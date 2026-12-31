module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_reindex
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level_map

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Mapping the level to its target commutes with reindexing. -/
@[blueprint "relative_cech_level_map_reindex"]
def relativeCechLevelMapReindex {I J : Type} (r : J → I) (f : F ⟶ G) (t : H ⟶ G) :
    relativeCechReindex r f t ≫ relativeCechLevelMap J f t ≅
      relativeCechLevelMap I f t ≫ relativeCechReindex r (𝟙 G) t :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro a b k
    ext x
    apply CategoricalPullback.hom_ext
    · let z := (f.naturality k).hom.toNatTrans.app x.fst
      change 𝟙 _ ≫ (𝟙 _ ≫ z ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) =
        (𝟙 _ ≫ (f.app b).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ z ≫ 𝟙 _) ≫
          (G.map k).toFunctor.map (𝟙 _)
      simp only [Category.id_comp, Category.comp_id]
      have hf := (f.app b).toFunctor.map_id ((F.map k).toFunctor.obj x.fst)
      have hg := (G.map k).toFunctor.map_id ((f.app a).toFunctor.obj x.fst)
      rw [hf, hg]
      repeat erw [Category.id_comp, Category.comp_id]
    · funext j
      change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) =
        (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (H.map k).toFunctor.map (𝟙 _)
      simp only [Category.id_comp, Category.comp_id]
      exact ((H.map k).toFunctor.map_id (x.snd (r j))).symm)

end HodgeAtoms.Stack
