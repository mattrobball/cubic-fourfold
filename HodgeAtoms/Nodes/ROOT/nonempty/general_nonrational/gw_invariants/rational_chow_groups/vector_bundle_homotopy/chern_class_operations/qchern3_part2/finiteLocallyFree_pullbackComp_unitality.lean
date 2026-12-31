module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The inverse composition comparison along an identity followed by the
identity-pullback comparison is the congruence comparison. -/
theorem finiteLocallyFree_pullbackComp_inv_id_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) :
    (FiniteLocallyFreeSheaf.pullbackComp (𝟙 X) f).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullbackId X).hom.app
          ((FiniteLocallyFreeSheaf.pullback f).obj E) =
      eqToHom (congrArg (fun g : X ⟶ Y => (FiniteLocallyFreeSheaf.pullback g).obj E)
        (Category.id_comp f)) := by
  apply ObjectProperty.hom_ext
  generalize hW : (Scheme.Modules.pullback (𝟙 X)).obj
    ((FiniteLocallyFreeSheaf.pullback f).obj E).obj = W
  have hobj : ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj
      ((FiniteLocallyFreeSheaf.pullback f).obj E)).obj = W :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 X)
      ((FiniteLocallyFreeSheaf.pullback f).obj E)).trans hW
  cases hobj
  generalize hW2 : (Scheme.Modules.pullback (𝟙 X ≫ f)).obj E.obj = W2
  have hobj2 : ((FiniteLocallyFreeSheaf.pullback (𝟙 X ≫ f)).obj E).obj = W2 :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 X ≫ f) E).trans hW2
  cases hobj2
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
  simp only [Category.assoc]
  generalize h23 : (by simp only [Functor.comp_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj] :
    (Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback (𝟙 X)).obj E.obj =
      ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj
        ((FiniteLocallyFreeSheaf.pullback f).obj E)).obj) = h23
  cases h23
  simp only [eqToHom_trans_assoc]
  have hnat := (Scheme.Modules.pullbackId X).hom.naturality
    (eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm)
  simp only [eqToHom_map, Functor.id_map] at hnat
  erw [hnat]
  simp only [AlgebraicGeometry.Scheme.Modules.pseudofunctor_right_unitality_app_assoc,
    eqToHom_trans, eqToHom_trans_assoc, ObjectProperty.eqToHom_hom]


/-- The inverse composition comparison along a morphism followed by an
identity is the congruence comparison, after pulling back the
identity-pullback comparison. -/
theorem finiteLocallyFree_pullbackComp_inv_map_pullbackId_app {X Y : Scheme.{u}}
    (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    (FiniteLocallyFreeSheaf.pullbackComp f (𝟙 Y)).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback f).map
          ((FiniteLocallyFreeSheaf.pullbackId Y).hom.app E) =
      eqToHom (congrArg (fun g : X ⟶ Y => (FiniteLocallyFreeSheaf.pullback g).obj E)
        (Category.comp_id f)) := by
  apply ObjectProperty.hom_ext
  generalize hW : (Scheme.Modules.pullback (𝟙 Y)).obj E.obj = W
  have hobj : ((FiniteLocallyFreeSheaf.pullback (𝟙 Y)).obj E).obj = W :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 Y) E).trans hW
  cases hobj
  generalize hW2 : (Scheme.Modules.pullback f).obj E.obj = W2
  have hobj2 : ((FiniteLocallyFreeSheaf.pullback f).obj E).obj = W2 :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj f E).trans hW2
  cases hobj2
  generalize hW3 : (Scheme.Modules.pullback (f ≫ 𝟙 Y)).obj E.obj = W3
  have hobj3 : ((FiniteLocallyFreeSheaf.pullback (f ≫ 𝟙 Y)).obj E).obj = W3 :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ 𝟙 Y) E).trans hW3
  cases hobj3
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
  rw [Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc]
  erw [show eqToHom _ ≫ ((Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullbackId Y).hom.app E.obj) ≫ eqToHom _) =
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId Y).hom.app E.obj) ≫
        eqToHom _ ≫ eqToHom _ from by
    erw [← Category.assoc, ← eqToHom_map]
    simp only [NatTrans.naturality, Functor.comp_map, Functor.id_map, eqToHom_map,
      Category.assoc]
]
  simp only [eqToHom_map,
    AlgebraicGeometry.Scheme.Modules.pseudofunctor_left_unitality_app_assoc,
    eqToHom_trans, eqToHom_trans_assoc, ObjectProperty.eqToHom_hom]
  rfl

end HodgeAtoms.Stack
