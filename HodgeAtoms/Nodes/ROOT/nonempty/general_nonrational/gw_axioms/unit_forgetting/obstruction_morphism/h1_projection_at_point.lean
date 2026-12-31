module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Where the slice contraction fixes the projected object and its comparison
is the identity, the descended projection cell is the projection of the
comparison with the slice output, up to the object transports. -/
theorem forgettingProjectionAtPoint
    {S : Scheme.{0}}
    {F G C : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X Y : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {r : F ⟶ G} {f : G ⟶ C} {g : F ⟶ C}
    (hC : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C.obj ⟨T⟩))
    (pr : r ≫ f ≅ g)
    (z : sliceExtension F ⟶ X) (w : sliceExtension G ⟶ Y)
    (l : Y ⟶ sliceExtension C) (m : X ⟶ sliceExtension C)
    (L : w ≫ l ≅ sliceExtensionMap f) (J : z ≫ m ≅ sliceExtensionMap g)
    (hL : ∀ T x, ∃ e, (L.hom.as.app T).toNatTrans.app x = eqToHom e)
    (hJ : ∀ T x, ∃ e, (J.inv.as.app T).toNatTrans.app x = eqToHom e)
    (R : X ⟶ Y) (h : z ≫ R ≅ sliceExtensionMap r ≫ w)
    (π : R ≫ l ≅ m)
    (hπ : z ◁ π.hom = (α_ z R l).inv ≫ h.hom ▷ l ≫
      ((α_ (sliceExtensionMap r) w l) ≪≫ whiskerLeftIso _ L ≪≫
        sliceExtensionMap_comp_iso hC r f ≪≫ sliceExtensionMapIso pr ≪≫ J.symm).hom)
    (T : Over S) (x : F.obj ⟨op T⟩)
    (hp : ∃ e, (pr.hom.as.app ⟨op T⟩).toNatTrans.app x = eqToHom e) :
    let t := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
    let a := (z.app t).toFunctor.obj ((inclFibre T.left T.hom).obj x)
    let b := (w.app t).toFunctor.obj ((inclFibre T.left T.hom).obj ((r.app ⟨op T⟩).toFunctor.obj x))
    ∃ (u : (R.app t).toFunctor.obj a ≅ b) (d : (l.app t).toFunctor.obj b = (m.app t).toFunctor.obj a),
      (π.hom.as.app t).toNatTrans.app a = (l.app t).toFunctor.map u.hom ≫ eqToHom d := by
  intro t a b
  let k := (inclFibre (F := F) T.left T.hom).obj x
  let y := ((sliceExtensionMap r).app t).toFunctor.obj k
  let j := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp h t)).app k
  let v := sliceMap_obj_inclFibre_eq r T.left T.hom x
  have hj : j.hom = (h.hom.as.app t).toNatTrans.app k := by
    simp only [j, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have h₀ := congrArg (fun α => (α.as.app t).toNatTrans.app k) hπ
  change (π.hom.as.app t).toNatTrans.app a = 𝟙 _ ≫
    (l.app t).toFunctor.map ((h.hom.as.app t).toNatTrans.app k) ≫ 𝟙 _ ≫
    (L.hom.as.app t).toNatTrans.app y ≫
    ((sliceExtensionMap_comp_iso hC r f).hom.as.app t).toNatTrans.app k ≫
    ((sliceExtensionMapIso pr).hom.as.app t).toNatTrans.app k ≫
    (J.inv.as.app t).toNatTrans.app k at h₀
  obtain ⟨d₁, h₁⟩ := hL t y
  obtain ⟨d₂, h₂⟩ := hJ t k
  obtain ⟨d₃, h₃⟩ := hp
  have h₄ := sliceExtensionMap_comp_iso_hom_app_inclFibre_eq hC r f T.left T.hom x
  have h₅ := sliceExtensionMapIso_hom_app_inclFibre pr T.left T.hom x
  erw [h₃, eqToHom_map, eqToHom_trans, eqToHom_trans] at h₅
  erw [Category.id_comp, Category.id_comp, h₁, h₂, h₄, h₅, eqToHom_trans, eqToHom_trans,
    eqToHom_trans] at h₀
  let u := j ≪≫ (w.app t).toFunctor.mapIso (eqToIso v)
  let d := (congrArg (l.app t).toFunctor.obj (congrArg (w.app t).toFunctor.obj v)).symm.trans
      (d₁.trans ((sliceExtensionMap_comp_obj_inclFibre_eq r f T.left T.hom x).trans
        ((Functor.congr_obj (sliceMap_inclFibre_eq (r ≫ f) T.left T.hom) x).trans
          ((congrArg (inclFibre (F := C) T.left T.hom).obj d₃).trans
            ((Functor.congr_obj (sliceMap_inclFibre_eq g T.left T.hom) x).symm.trans d₂)))))
  refine ⟨u, d, ?_⟩
  simp only [u, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, hj,
    eqToHom_map, Category.assoc, eqToHom_trans]
  exact h₀

end HodgeAtoms.Stack
