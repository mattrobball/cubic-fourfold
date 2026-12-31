module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}

/-- Reindex the lifts in every fibre. The object of the source and its morphisms
are retained by this change of Čech index. -/
@[blueprint "relative_cech_reindex"]
def relativeCechReindex {I J : Type} (r : J → I) (f : F ⟶ G) (t : H ⟶ G) :
    relativeCechLevel.{_, _, w, z} I f t ⟶ relativeCechLevel.{_, _, w, z} J f t where
  app a := (RelativeCechFibre.reindex (f := (f.app a).toFunctor)
    (t := (t.app a).toFunctor) r).toCatHom
  naturality k := Iso.refl _
  naturality_naturality := by
    intro a b k l e
    obtain rfl : k = l := LocallyDiscrete.eq_of_hom e
    obtain rfl : e = 𝟙 k := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    ext x
    apply CategoricalPullback.hom_ext
    · rfl
    · rfl
  naturality_id a := by
    ext x
    let x' := (RelativeCechFibre.reindex r).obj x
    let fI := f ≫ relativeCechPowerDiagonal I G
    let tI := relativeCechPowerHom I t
    let fJ := f ≫ relativeCechPowerDiagonal J G
    let tJ := relativeCechPowerHom J t
    let iI := (twoFibreProductMapId.{w, z} fI tI a.as).hom.app x
    let iJ := (twoFibreProductMapId.{w, z} fJ tJ a.as).hom.app x'
    have hI := twoFibreProductMapId_app.{w, z} fI tI a.as x
    have hJ := twoFibreProductMapId_app.{w, z} fJ tJ a.as x'
    apply CategoricalPullback.hom_ext
    · change 𝟙 _ ≫ iJ.fst = iI.fst ≫ 𝟙 _ ≫ 𝟙 _
      simpa only [Category.id_comp, Category.comp_id] using hJ.1.trans hI.1.symm
    · funext j
      change 𝟙 _ ≫ iJ.snd j = iI.snd (r j) ≫ 𝟙 _ ≫ 𝟙 _
      simpa only [Category.id_comp, Category.comp_id] using
        (congrFun hJ.2.1 j).trans (congrFun hI.2.1 (r j)).symm
  naturality_comp {a b c} k l := by
    ext x
    let x' := (RelativeCechFibre.reindex r).obj x
    let fI := f ≫ relativeCechPowerDiagonal I G
    let tI := relativeCechPowerHom I t
    let fJ := f ≫ relativeCechPowerDiagonal J G
    let tJ := relativeCechPowerHom J t
    let cI := (TauCeti.Stack.twoFiberProduct.mapCompIso.{z, w} fI tI k.as l.as (k.as ≫ l.as) rfl).hom.app x
    let cJ := (TauCeti.Stack.twoFiberProduct.mapCompIso.{z, w} fJ tJ k.as l.as (k.as ≫ l.as) rfl).hom.app x'
    have hI := twoFibreProductMapComp_app.{w, z} fI tI k.as l.as x
    have hJ := twoFibreProductMapComp_app.{w, z} fJ tJ k.as l.as x'
    apply CategoricalPullback.hom_ext
    · change 𝟙 _ ≫ cJ.fst = cI.fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (F.map l).toFunctor.map (𝟙 _) ≫ 𝟙 _
      rw [Functor.map_id]
      erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
      exact hJ.1.trans hI.1.symm
    · funext j
      change 𝟙 _ ≫ cJ.snd j =
        cI.snd (r j) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (H.map l).toFunctor.map (𝟙 _) ≫ 𝟙 _
      rw [Functor.map_id]
      erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
      exact (congrFun hJ.2.1 j).trans (congrFun hI.2.1 (r j)).symm

end HodgeAtoms.Stack
