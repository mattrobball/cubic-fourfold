module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.extension_iso
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex_curve.api
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex_curve.api
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.inclFibre

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {B S : Scheme.{0}} (b : B ⟶ S) (M : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1})


/-- The comparison of the inclusion on a test and on the composite test. -/
def changeSliceFibreIso
    {j : (Over.forget B).op.toPseudofunctor.comp M ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension ((Over.forget B).op.toPseudofunctor.comp M))}
    {l : (Over.forget S).op.toPseudofunctor.comp M ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension ((Over.forget S).op.toPseudofunctor.comp M))}
    (hj : IsSliceInclusion.{1,0,0,1} ((Over.forget B).op.toPseudofunctor.comp M) j)
    (hl : IsSliceInclusion.{1,0,0,1} ((Over.forget S).op.toPseudofunctor.comp M) l)
    {g : sliceExtension ((Over.forget B).op.toPseudofunctor.comp M) ⟶ sliceExtension ((Over.forget S).op.toPseudofunctor.comp M)}
    (β : j ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft g ≅ reindexSliceRestriction b M _ l)
    (T : Scheme.{0}) (u : T ⟶ B) :
    inclFibre (F := (Over.forget B).op.toPseudofunctor.comp M) T u ⋙ (g.app ⟨op T⟩).toFunctor ≅
      inclFibre (F := (Over.forget S).op.toPseudofunctor.comp M) T (u ≫ b) :=
  Functor.isoWhiskerRight (eqToIso (hj.choose (Over.mk u))).symm _ ≪≫
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨op (Over.mk u)⟩) ≪≫
    eqToIso (hl.choose (Over.mk (u ≫ b)))

/-- Reindex a commutative square from a slice map to an ambient map. -/
theorem reindexSliceToRestriction_square
    {D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {R N : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (q : D ⟶ (Over.forget S).op.toPseudofunctor.comp M) (s : R ⟶ N)
    (k : D ⟶ (Over.forget S).op.toPseudofunctor.comp R)
    (l : (Over.forget S).op.toPseudofunctor.comp M ⟶ (Over.forget S).op.toPseudofunctor.comp N)
    (h : k ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft s = q ≫ l) :
    reindexSliceToRestriction b k ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft s =
      reindexSliceToRestriction b q ≫ reindexSliceRestriction b M N l :=
  congrArg (reindexSliceToRestriction b (D := D) (M := N)) h

/-- Evaluate the extension of the forgetful comparison on a single test. -/
theorem sliceExtensionMap_reindex_fibre
    {A : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (a : A ⟶ (Over.map b).op.toPseudofunctor.comp D)
    (p : A ⟶ (Over.forget B).op.toPseudofunctor.comp M) (q : D ⟶ (Over.forget S).op.toPseudofunctor.comp M)
    (γ : a ≫ reindexSliceToRestriction b q ≅ p)
    {i : A ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension A)}
    {j : (Over.forget B).op.toPseudofunctor.comp M ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension ((Over.forget B).op.toPseudofunctor.comp M))}
    {k : D ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension D)}
    {l : (Over.forget S).op.toPseudofunctor.comp M ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension ((Over.forget S).op.toPseudofunctor.comp M))}
    (hi : IsSliceInclusion.{1,0,0,1} A i)
    (hj : IsSliceInclusion.{1,0,0,1} ((Over.forget B).op.toPseudofunctor.comp M) j)
    (hk : IsSliceInclusion.{1,0,0,1} D k)
    (hl : IsSliceInclusion.{1,0,0,1} ((Over.forget S).op.toPseudofunctor.comp M) l)
    (f : sliceExtension A ⟶ sliceExtension D)
    (g : sliceExtension ((Over.forget B).op.toPseudofunctor.comp M) ⟶ sliceExtension ((Over.forget S).op.toPseudofunctor.comp M))
    (α : i ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft f ≅ a ≫ reindexSliceToRestriction b k)
    (β : j ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft g ≅ reindexSliceRestriction b M _ l) :
    ∃ e : f ≫ sliceExtensionMap q ≅ sliceExtensionMap p ≫ g,
      ∀ (T : Scheme.{0}) (u : T ⟶ B) (x : A.obj ⟨op (Over.mk u)⟩),
        let y := (a.app ⟨op (Over.mk u)⟩).toFunctor.obj x
        ∃ (I : (f.app ⟨op T⟩).toFunctor.obj ((inclFibre T u).obj x) ≅
            (inclFibre (F := D) T (u ≫ b)).obj y)
          (δ : (q.app ⟨op (Over.mk (u ≫ b))⟩).toFunctor.obj y ≅
            (p.app ⟨op (Over.mk u)⟩).toFunctor.obj x),
          HEq δ.hom ((γ.hom.as.app ⟨op (Over.mk u)⟩).toNatTrans.app x) ∧
          (e.hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T u).obj x) =
            ((sliceExtensionMap q).app ⟨op T⟩).toFunctor.map I.hom ≫
              eqToHom (Functor.congr_obj (sliceMap_inclFibre_eq q T (u ≫ b)) y) ≫
              (inclFibre (F := (Over.forget S).op.toPseudofunctor.comp M) T (u ≫ b)).map δ.hom ≫
              (changeSliceFibreIso b M hj hl β T u).inv.app ((p.app ⟨op (Over.mk u)⟩).toFunctor.obj x) ≫
              (g.app ⟨op T⟩).toFunctor.map
                (eqToHom (Functor.congr_obj (sliceMap_inclFibre_eq p T u) x).symm) := by
  have h : reindexSliceToRestriction b k ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft (sliceExtensionMap q) =
      reindexSliceToRestriction b q ≫ reindexSliceRestriction b M _ l :=
    reindexSliceToRestriction_square b M q (sliceExtensionMap q) k l
      (sliceExtensionMap_comp_inclusion hk hl q)
  obtain ⟨e, he⟩ := sliceExtensionMap_naturalityIso p a _ γ (sliceExtensionMap q)
    i j _ _ hi hj f g α β h
  refine ⟨e, ?_⟩
  rcases i with ⟨app, nat, h1, h2, h3⟩
  obtain rfl : app = fun t : LocallyDiscrete (Over B)ᵒᵖ =>
      (inclFibre (F := A) t.as.unop.left t.as.unop.hom).toCatHom := by
    funext t
    exact Cat.Hom.ext (hi.choose t.as.unop)
  rcases j with ⟨app, nat, h1, h2, h3⟩
  obtain rfl : app = fun t : LocallyDiscrete (Over B)ᵒᵖ =>
      (inclFibre (F := ((Over.forget B).op.toPseudofunctor.comp M)) t.as.unop.left t.as.unop.hom).toCatHom := by
    funext t
    exact Cat.Hom.ext (hj.choose t.as.unop)
  rcases k with ⟨app, nat, h1, h2, h3⟩
  obtain rfl : app = fun t : LocallyDiscrete (Over S)ᵒᵖ =>
      (inclFibre (F := D) t.as.unop.left t.as.unop.hom).toCatHom := by
    funext t
    exact Cat.Hom.ext (hk.choose t.as.unop)
  rcases l with ⟨app, nat, h1, h2, h3⟩
  obtain rfl : app = fun t : LocallyDiscrete (Over S)ᵒᵖ =>
      (inclFibre (F := ((Over.forget S).op.toPseudofunctor.comp M)) t.as.unop.left t.as.unop.hom).toCatHom := by
    funext t
    exact Cat.Hom.ext (hl.choose t.as.unop)
  intro T u x y
  let U : LocallyDiscrete (Over B)ᵒᵖ := ⟨op (Over.mk u)⟩
  refine ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α U)).app x,
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ U)).app x, ?_, ?_⟩
  · simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    <;> rfl
  · simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      changeSliceFibreIso, Iso.trans_inv, Iso.symm_inv, eqToIso.inv, eqToIso.hom,
      NatTrans.comp_app, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv,
      Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, eqToHom_refl, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
    erw [Category.comp_id]
    exact he T u x

end HodgeAtoms.Stack
