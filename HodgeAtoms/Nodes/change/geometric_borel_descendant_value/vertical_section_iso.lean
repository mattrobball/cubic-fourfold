module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_marked_section
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso

public section

open CategoryTheory Opposite CategoryTheory.Functor
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

universe u v w z
set_option backward.isDefEq.respectTransparency false

/-- When strong maps are determined by pointwise vertical isomorphisms,
a total diagram marked over the tests can be compared naturally with
the prescribed strong map, retaining the marking. -/
theorem sectionTotalMarkedIso {C : Type u} [Category.{v} C] {S : C}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v w, max u v z}}
    {G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, z}}
    (hG : ∀ U : Cᵒᵖ, IsGroupoid ((sliceExtension G).obj ⟨U⟩))
    (W : F.CoGrothendieck ⥤ G.CoGrothendieck)
    (p : W ⋙ totalProj G ≅ CoGrothendieck.forget F)
    (g : F ⟶ sliceExtension G) :
    let L := sliceExtensionTotalComparison G
    let q := sliceExtensionTotalComparisonProjection G
    let R := CoGrothendieck.map g ⋙ L
    (∀ f : F ⟶ sliceExtension G,
      (∀ x, ∃ e : (CoGrothendieck.map f ⋙ L).obj x ≅ R.obj x,
        (totalProj G).map e.hom ≫ q.hom.app ((CoGrothendieck.map g).obj x) =
          q.hom.app ((CoGrothendieck.map f).obj x)) → Nonempty (f ≅ g)) →
    (∀ x, ∃ e : W.obj x ≅ R.obj x,
      (totalProj G).map e.hom ≫ q.hom.app ((CoGrothendieck.map g).obj x) = p.hom.app x) →
    ∃ e : W ≅ R, ∀ x,
      (totalProj G).map (e.hom.app x) ≫ q.hom.app ((CoGrothendieck.map g).obj x) = p.hom.app x := by
  intro L q R hn hp
  obtain ⟨f,i,hi,_⟩ := sliceExtensionStrongOfTotalMarked hG W p
  obtain ⟨j⟩ := hn f (by
    intro x
    obtain ⟨e,he⟩ := hp x
    refine ⟨i.app x ≪≫ e,?_⟩
    rw [Iso.trans_hom, Functor.map_comp, Category.assoc, he]
    exact hi x)
  let k := coGrothendieckMapIso j
  refine ⟨i.symm ≪≫ isoWhiskerRight k L,?_⟩
  intro x
  have h := q.hom.naturality (k.hom.app x)
  have hv : (CoGrothendieck.forget (sliceExtension G)).map (k.hom.app x) = 𝟙 x.base := by
    rw [show k = coGrothendieckMapIso j from rfl, coGrothendieckMapIso_hom_app]
    rfl
  erw [hv, Category.comp_id] at h
  change (totalProj G).map (i.inv.app x ≫ L.map (k.hom.app x)) ≫ _ = _
  rw [Functor.map_comp, Category.assoc]
  refine (congrArg ((totalProj G).map (i.inv.app x) ≫ ·) h).trans ?_
  erw [← hi x, ← Category.assoc, ← Functor.map_comp, i.inv_hom_id_app, Functor.map_id,
    Category.id_comp]

end HodgeAtoms.Stack
