module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.on_fibre.api
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.on_fibre.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex.comp.api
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


/-- Compute the projection cell on the summand corresponding to a test. -/
theorem sliceExtensionProjection_reindex_fibre
    (N : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}) (π : N ⟶ M) :
    let A := (Over.forget B).op.toPseudofunctor.comp N
    let D := (Over.forget S).op.toPseudofunctor.comp N
    let p := (Over.forget B).op.toPseudofunctor.whiskerLeft π
    let q := (Over.forget S).op.toPseudofunctor.whiskerLeft π
    ∀ {i : A ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension A)}
    {j : (Over.forget B).op.toPseudofunctor.comp M ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension ((Over.forget B).op.toPseudofunctor.comp M))}
    {k : D ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension D)}
    {l : (Over.forget S).op.toPseudofunctor.comp M ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension ((Over.forget S).op.toPseudofunctor.comp M))}
    (_hi : IsSliceInclusion.{1,0,0,1} A i)
    (hj : IsSliceInclusion.{1,0,0,1} ((Over.forget B).op.toPseudofunctor.comp M) j)
    (_hk : IsSliceInclusion.{1,0,0,1} D k)
    (hl : IsSliceInclusion.{1,0,0,1} ((Over.forget S).op.toPseudofunctor.comp M) l)
    (f : sliceExtension A ⟶ sliceExtension D)
    (g : sliceExtension ((Over.forget B).op.toPseudofunctor.comp M) ⟶ sliceExtension ((Over.forget S).op.toPseudofunctor.comp M))
    (_α : i ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft f ≅ reindexSliceRestriction b N _ k)
    (β : j ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft g ≅ reindexSliceRestriction b M _ l),
    ∃ e : f ≫ sliceExtensionMap q ≅ sliceExtensionMap p ≫ g,
      ∀ (T : Scheme.{0}) (u : T ⟶ B) (x : A.obj ⟨op (Over.mk u)⟩),
        ∃ I : (f.app ⟨op T⟩).toFunctor.obj ((inclFibre T u).obj x) ≅
            (inclFibre (F := D) T (u ≫ b)).obj x,
          (e.hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T u).obj x) =
            ((sliceExtensionMap q).app ⟨op T⟩).toFunctor.map I.hom ≫
              eqToHom (Functor.congr_obj (sliceMap_inclFibre_eq q T (u ≫ b)) x) ≫
              (changeSliceFibreIso b M hj hl β T u).inv.app ((p.app ⟨op (Over.mk u)⟩).toFunctor.obj x) ≫
              (g.app ⟨op T⟩).toFunctor.map
                (eqToHom (Functor.congr_obj (sliceMap_inclFibre_eq p T u) x).symm) := by
  intro A D p q i j k l hi hj hk hl f g α β
  have h := reindexSliceRestriction_comp b N M _ _ π (sliceExtensionMap q) k l
    (sliceExtensionMap_comp_inclusion hk hl q)
  obtain ⟨e, he⟩ := reindexSliceRestriction_naturality p (sliceExtensionMap q)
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
  intro T u x
  let U : LocallyDiscrete (Over B)ᵒᵖ := ⟨op (Over.mk u)⟩
  refine ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α U)).app x, ?_⟩
  · simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      changeSliceFibreIso, Iso.trans_inv, Iso.symm_inv, eqToIso.inv, eqToIso.hom,
      NatTrans.comp_app, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv,
      Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, eqToHom_refl, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
    erw [Category.comp_id]
    exact he T u x

end HodgeAtoms.Stack
