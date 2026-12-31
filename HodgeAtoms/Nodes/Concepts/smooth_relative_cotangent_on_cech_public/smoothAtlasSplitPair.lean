module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.SemiSimplicialSplitPair
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.schemePresheafTwoFibrePresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullbackULift_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level_map
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.iso_pair_space.triple_space
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api

public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace IsAlgebraicSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Functoriality of `schemePresheafTwoFibrePresheaf` for a square `q₁ ≫ R ≅ φ ≫ q₂`. -/
private def twoFibrePresheafMap {F₁ F₂ : SchemePresheaf.{u}} {Z₁ Z₂ : SchPseudofunctor.{u}}
    {q₁ : Pseudofunctor.ofPresheaf.{u + 1} F₁ ⟶ Z₁}
    {q₂ : Pseudofunctor.ofPresheaf.{u + 1} F₂ ⟶ Z₂}
    (φ : F₁ ⟶ F₂) (R : Z₁ ⟶ Z₂)
    (α : q₁ ≫ R ≅ HodgeAtoms.Stack.ofPresheafHom φ ≫ q₂) :
    schemePresheafTwoFibrePresheaf F₁ F₁ q₁ q₁ ⟶
      schemePresheafTwoFibrePresheaf F₂ F₂ q₂ q₂ where
  app T := TypeCat.ofHom fun p =>
    let αT := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T⟩)
    { fst := Discrete.mk (φ.app T p.fst.as)
      snd := Discrete.mk (φ.app T p.snd.as)
      iso := (αT.app (ULift.up p.fst)).symm ≪≫
        (R.app ⟨T⟩).toFunctor.mapIso p.iso ≪≫ αT.app (ULift.up p.snd) }
  naturality {T T'} f := by
    ext p
    let c₁ : CategoricalPullback (q₂.app ⟨T'⟩).toFunctor (q₂.app ⟨T'⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk (φ.app T' (F₁.map f p.fst.as))),
        ULift.up (Discrete.mk (φ.app T' (F₁.map f p.snd.as))),
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T'⟩)).app
          (ULift.up (Discrete.mk (F₁.map f p.fst.as)))).symm ≪≫
          (R.app ⟨T'⟩).toFunctor.mapIso
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} q₁ q₁).map f.toLoc).toFunctor.obj
              ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩).iso ≪≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T'⟩)).app
            (ULift.up (Discrete.mk (F₁.map f p.snd.as)))⟩
    let c₂ : CategoricalPullback (q₂.app ⟨T'⟩).toFunctor (q₂.app ⟨T'⟩).toFunctor :=
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q₂ q₂).map f.toLoc).toFunctor.obj
        ⟨ULift.up (Discrete.mk (φ.app T p.fst.as)),
          ULift.up (Discrete.mk (φ.app T p.snd.as)),
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T⟩)).app (ULift.up p.fst)).symm ≪≫
            (R.app ⟨T⟩).toFunctor.mapIso p.iso ≪≫
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T⟩)).app (ULift.up p.snd)⟩
    have hnat (x : (Pseudofunctor.ofPresheaf.{u + 1} F₁).obj ⟨T⟩) :
        (R.app ⟨T'⟩).toFunctor.map ((q₁.naturality f.toLoc).hom.toNatTrans.app x) ≫
            (R.naturality f.toLoc).hom.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj x) ≫
              (Z₂.map f.toLoc).toFunctor.map ((α.hom.as.app ⟨T⟩).toNatTrans.app x) =
          (α.hom.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁.map f x.down.as))) ≫
            (q₂.app ⟨T'⟩).toFunctor.map
              (((HodgeAtoms.Stack.ofPresheafHom φ).naturality f.toLoc).hom.toNatTrans.app x) ≫
            (q₂.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.app T x.down.as))) := by
      have h := congrArg (fun m => m.toNatTrans.app x) (α.hom.as.naturality f.toLoc)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app, Category.assoc] at h
      exact h.symm
    have hinv (x : (Pseudofunctor.ofPresheaf.{u + 1} F₁).obj ⟨T⟩) :
        (α.inv.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁.map f x.down.as))) ≫
            (R.app ⟨T'⟩).toFunctor.map ((q₁.naturality f.toLoc).hom.toNatTrans.app x) ≫
              (R.naturality f.toLoc).hom.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj x) =
          (q₂.app ⟨T'⟩).toFunctor.map
              (((HodgeAtoms.Stack.ofPresheafHom φ).naturality f.toLoc).hom.toNatTrans.app x) ≫
            (q₂.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.app T x.down.as))) ≫
              (Z₂.map f.toLoc).toFunctor.map ((α.inv.as.app ⟨T⟩).toNatTrans.app x) := by
      have hαT : (α.hom.as.app ⟨T⟩).toNatTrans.app x ≫ (α.inv.as.app ⟨T⟩).toNatTrans.app x = 𝟙 _ :=
        congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app x) α.hom_inv_id
      have hαT' : (α.inv.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁.map f x.down.as))) ≫
          (α.hom.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁.map f x.down.as))) = 𝟙 _ :=
        congrArg (fun m => (m.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁.map f x.down.as))))
          α.inv_hom_id
      calc
        _ = (α.inv.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁.map f x.down.as))) ≫
              ((R.app ⟨T'⟩).toFunctor.map ((q₁.naturality f.toLoc).hom.toNatTrans.app x) ≫
                (R.naturality f.toLoc).hom.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj x) ≫
                  (Z₂.map f.toLoc).toFunctor.map ((α.hom.as.app ⟨T⟩).toNatTrans.app x)) ≫
                (Z₂.map f.toLoc).toFunctor.map ((α.inv.as.app ⟨T⟩).toNatTrans.app x) := by
          simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, hαT]
          erw [CategoryTheory.Functor.map_id, Category.comp_id]
        _ = (α.inv.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁.map f x.down.as))) ≫
              ((α.hom.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁.map f x.down.as))) ≫
                (q₂.app ⟨T'⟩).toFunctor.map
                  (((HodgeAtoms.Stack.ofPresheafHom φ).naturality f.toLoc).hom.toNatTrans.app x) ≫
                (q₂.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.app T x.down.as)))) ≫
                (Z₂.map f.toLoc).toFunctor.map ((α.inv.as.app ⟨T⟩).toNatTrans.app x) := by
          rw [hnat x]
        _ = _ := by
          simp only [← Category.assoc]
          rw [hαT', Category.id_comp, Category.assoc]
    have hnat_inv (x : (Pseudofunctor.ofPresheaf.{u + 1} F₁).obj ⟨T⟩) :
        (R.naturality f.toLoc).inv.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj x) ≫
            (R.app ⟨T'⟩).toFunctor.map ((q₁.naturality f.toLoc).inv.toNatTrans.app x) ≫
              (α.hom.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁.map f x.down.as))) ≫
                (q₂.app ⟨T'⟩).toFunctor.map
                  (((HodgeAtoms.Stack.ofPresheafHom φ).naturality f.toLoc).hom.toNatTrans.app x) =
          (Z₂.map f.toLoc).toFunctor.map ((α.hom.as.app ⟨T⟩).toNatTrans.app x) ≫
            (q₂.naturality f.toLoc).inv.toNatTrans.app
              (ULift.up (Discrete.mk (φ.app T x.down.as))) := by
      have hR : (R.naturality f.toLoc).inv.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj x) ≫
          (R.naturality f.toLoc).hom.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj x) = 𝟙 _ :=
        congrArg (fun m => m.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj x)) (R.naturality f.toLoc).inv_hom_id
      have hq1 : (q₁.naturality f.toLoc).inv.toNatTrans.app x ≫
          (q₁.naturality f.toLoc).hom.toNatTrans.app x = 𝟙 _ :=
        congrArg (fun m => m.toNatTrans.app x) (q₁.naturality f.toLoc).inv_hom_id
      have hq2 : (q₂.naturality f.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (φ.app T x.down.as))) ≫
          (q₂.naturality f.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk (φ.app T x.down.as))) = 𝟙 _ :=
        congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk (φ.app T x.down.as))))
          (q₂.naturality f.toLoc).hom_inv_id
      calc
        _ = (R.naturality f.toLoc).inv.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj x) ≫
              (R.app ⟨T'⟩).toFunctor.map ((q₁.naturality f.toLoc).inv.toNatTrans.app x) ≫
                ((α.hom.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁.map f x.down.as))) ≫
                  (q₂.app ⟨T'⟩).toFunctor.map
                    (((HodgeAtoms.Stack.ofPresheafHom φ).naturality f.toLoc).hom.toNatTrans.app x) ≫
                  (q₂.naturality f.toLoc).hom.toNatTrans.app
                    (ULift.up (Discrete.mk (φ.app T x.down.as)))) ≫
                  (q₂.naturality f.toLoc).inv.toNatTrans.app
                    (ULift.up (Discrete.mk (φ.app T x.down.as))) := by
          simp only [Category.assoc]
          erw [hq2, Category.comp_id]
        _ = (R.naturality f.toLoc).inv.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj x) ≫
              (R.app ⟨T'⟩).toFunctor.map ((q₁.naturality f.toLoc).inv.toNatTrans.app x) ≫
                ((R.app ⟨T'⟩).toFunctor.map ((q₁.naturality f.toLoc).hom.toNatTrans.app x) ≫
                  (R.naturality f.toLoc).hom.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj x) ≫
                    (Z₂.map f.toLoc).toFunctor.map ((α.hom.as.app ⟨T⟩).toNatTrans.app x)) ≫
                  (q₂.naturality f.toLoc).inv.toNatTrans.app
                    (ULift.up (Discrete.mk (φ.app T x.down.as))) := by
          rw [← hnat x]
        _ = _ := by
          rw [← Category.assoc ((R.app ⟨T'⟩).toFunctor.map ((q₁.naturality f.toLoc).inv.toNatTrans.app x)),
            ← Category.assoc ((R.app ⟨T'⟩).toFunctor.map ((q₁.naturality f.toLoc).inv.toNatTrans.app x)),
            ← CategoryTheory.Functor.map_comp, hq1]
          erw [CategoryTheory.Functor.map_id, Category.id_comp]
          rw [← Category.assoc ((R.naturality f.toLoc).inv.toNatTrans.app _),
            ← Category.assoc ((R.naturality f.toLoc).inv.toNatTrans.app _),
            hR, Category.id_comp]
    have hhom : c₁ ⟶ c₂ :=
      { fst := ((HodgeAtoms.Stack.ofPresheafHom φ).naturality f.toLoc).hom.toNatTrans.app (ULift.up p.fst)
        snd := ((HodgeAtoms.Stack.ofPresheafHom φ).naturality f.toLoc).hom.toNatTrans.app (ULift.up p.snd)
        w := by
          have hc1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} q₁ q₁ f ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
          have hc2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} q₂ q₂ f
            ⟨ULift.up (Discrete.mk (φ.app T p.fst.as)),
              ULift.up (Discrete.mk (φ.app T p.snd.as)),
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T⟩)).app (ULift.up p.fst)).symm ≪≫
                (R.app ⟨T⟩).toFunctor.mapIso p.iso ≪≫
                (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T⟩)).app (ULift.up p.snd)⟩
          have hRnat := (R.naturality f.toLoc).hom.toNatTrans.naturality p.iso.hom
          have hRinv : (R.app ⟨T'⟩).toFunctor.map ((Z₁.map f.toLoc).toFunctor.map p.iso.hom) =
              (R.naturality f.toLoc).hom.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.fst)) ≫
                (Z₂.map f.toLoc).toFunctor.map ((R.app ⟨T⟩).toFunctor.map p.iso.hom) ≫
                  (R.naturality f.toLoc).inv.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)) := by
            have hR2 : (R.naturality f.toLoc).hom.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)) ≫
                (R.naturality f.toLoc).inv.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)) = 𝟙 _ :=
              congrArg (fun m => m.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)))
                (R.naturality f.toLoc).hom_inv_id
            change (R.app ⟨T'⟩).toFunctor.map ((Z₁.map f.toLoc).toFunctor.map p.iso.hom) ≫
                (R.naturality f.toLoc).hom.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)) =
              (R.naturality f.toLoc).hom.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.fst)) ≫
                (Z₂.map f.toLoc).toFunctor.map ((R.app ⟨T⟩).toFunctor.map p.iso.hom) at hRnat
            calc
              (R.app ⟨T'⟩).toFunctor.map ((Z₁.map f.toLoc).toFunctor.map p.iso.hom)
                  = (R.app ⟨T'⟩).toFunctor.map ((Z₁.map f.toLoc).toFunctor.map p.iso.hom) ≫ 𝟙 _ :=
                (Category.comp_id _).symm
              _ = (R.app ⟨T'⟩).toFunctor.map ((Z₁.map f.toLoc).toFunctor.map p.iso.hom) ≫
                    ((R.naturality f.toLoc).hom.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)) ≫
                      (R.naturality f.toLoc).inv.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.snd))) := by
                erw [hR2]; rfl
              _ = _ := by
                rw [← Category.assoc, hRnat, Category.assoc]
          change (q₂.app ⟨T'⟩).toFunctor.map
              (((HodgeAtoms.Stack.ofPresheafHom φ).naturality f.toLoc).hom.toNatTrans.app (ULift.up p.fst)) ≫
              c₂.iso.hom =
            c₁.iso.hom ≫ (q₂.app ⟨T'⟩).toFunctor.map
              (((HodgeAtoms.Stack.ofPresheafHom φ).naturality f.toLoc).hom.toNatTrans.app (ULift.up p.snd))
          rw [hc2]
          simp only [c₁, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, hc1,
            CategoryTheory.Functor.map_comp, Category.assoc]
          rw [hRinv]
          simp only [Category.assoc]
          have h1 := hinv (ULift.up p.fst)
          have h2 := hnat_inv (ULift.up p.snd)
          have hαhom (A : Scheme.{u}ᵒᵖ) (y : (Pseudofunctor.ofPresheaf.{u + 1} F₁).obj ⟨A⟩) :
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨A⟩)).app y).hom =
                (α.hom.as.app ⟨A⟩).toNatTrans.app y := by
            simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          have hαinv (A : Scheme.{u}ᵒᵖ) (y : (Pseudofunctor.ofPresheaf.{u + 1} F₁).obj ⟨A⟩) :
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨A⟩)).app y).inv =
                (α.inv.as.app ⟨A⟩).toNatTrans.app y := by
            simp only [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
          rw [hαinv T, hαhom T, hαinv T', hαhom T']
          calc
            _ = ((q₂.app ⟨T'⟩).toFunctor.map
                  (((HodgeAtoms.Stack.ofPresheafHom φ).naturality f.toLoc).hom.toNatTrans.app (ULift.up p.fst)) ≫
                (q₂.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.app T p.fst.as))) ≫
                  (Z₂.map f.toLoc).toFunctor.map ((α.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst))) ≫
                (Z₂.map f.toLoc).toFunctor.map ((R.app ⟨T⟩).toFunctor.map p.iso.hom) ≫
                  (Z₂.map f.toLoc).toFunctor.map ((α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.snd)) ≫
                    (q₂.naturality f.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk (φ.app T p.snd.as))) := by
              simp only [Category.assoc]
            _ = ((α.inv.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁.map f p.fst.as))) ≫
                  (R.app ⟨T'⟩).toFunctor.map ((q₁.naturality f.toLoc).hom.toNatTrans.app (ULift.up p.fst)) ≫
                    (R.naturality f.toLoc).hom.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.fst))) ≫
                (Z₂.map f.toLoc).toFunctor.map ((R.app ⟨T⟩).toFunctor.map p.iso.hom) ≫
                  ((R.naturality f.toLoc).inv.toNatTrans.app ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)) ≫
                    (R.app ⟨T'⟩).toFunctor.map ((q₁.naturality f.toLoc).inv.toNatTrans.app (ULift.up p.snd)) ≫
                      (α.hom.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁.map f p.snd.as))) ≫
                        (q₂.app ⟨T'⟩).toFunctor.map
                          (((HodgeAtoms.Stack.ofPresheafHom φ).naturality f.toLoc).hom.toNatTrans.app (ULift.up p.snd))) := by
              rw [← h1, ← h2]
            _ = _ := by
              simp only [Category.assoc] }
    have heq := categoricalPullbackULift_eq_of_hom hhom
    exact congrArg (fun c : CategoricalPullback (q₂.app ⟨T'⟩).toFunctor (q₂.app ⟨T'⟩).toFunctor =>
      (⟨c.fst.down, c.snd.down, c.iso⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (q₂.app ⟨T'⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (q₂.app ⟨T'⟩).toFunctor))) heq

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal morphism `F ⟶ schemePresheafTwoFibrePresheaf F F q q`. -/
private def twoFibrePresheafDiag {F : SchemePresheaf.{u}} {Z : SchPseudofunctor.{u}}
    (q : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ Z) :
    F ⟶ schemePresheafTwoFibrePresheaf F F q q where
  app _ := TypeCat.ofHom fun x =>
    { fst := Discrete.mk x
      snd := Discrete.mk x
      iso := Iso.refl _ }
  naturality {T T'} f := by
    ext x
    have hq := twoFibreProduct_map_obj_iso_hom.{u, u + 1} q q f
      ⟨ULift.up (Discrete.mk x), ULift.up (Discrete.mk x), Iso.refl _⟩
    have hid : (q.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (q.naturality f.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ :=
      congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
        (q.naturality f.toLoc).hom_inv_id
    have heq : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} q q).map f.toLoc).toFunctor.obj
        ⟨ULift.up (Discrete.mk x), ULift.up (Discrete.mk x), Iso.refl _⟩).iso = Iso.refl _ := by
      apply Iso.ext
      rw [hq]
      change (q.naturality f.toLoc).hom.toNatTrans.app _ ≫
          (Z.map f.toLoc).toFunctor.map (𝟙 _) ≫
            (q.naturality f.toLoc).inv.toNatTrans.app _ = 𝟙 _
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact hid
    show ({ fst := Discrete.mk _, snd := Discrete.mk _, iso := Iso.refl _ } :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (q.app ⟨T'⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (q.app ⟨T'⟩).toFunctor)) =
      { fst := Discrete.mk _, snd := Discrete.mk _, iso := _ }
    congr 1
    exact heq.symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the diagonal morphism with respect to `twoFibrePresheafMap`. -/
private theorem twoFibrePresheafDiag_natural {F₁ F₂ : SchemePresheaf.{u}}
    {Z₁ Z₂ : SchPseudofunctor.{u}}
    {q₁ : Pseudofunctor.ofPresheaf.{u + 1} F₁ ⟶ Z₁}
    {q₂ : Pseudofunctor.ofPresheaf.{u + 1} F₂ ⟶ Z₂}
    (φ : F₁ ⟶ F₂) (R : Z₁ ⟶ Z₂)
    (α : q₁ ≫ R ≅ HodgeAtoms.Stack.ofPresheafHom φ ≫ q₂) :
    φ ≫ twoFibrePresheafDiag q₂ = twoFibrePresheafDiag q₁ ≫ twoFibrePresheafMap φ R α := by
  ext T x
  let αT := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T⟩)
  let x' : (Pseudofunctor.ofPresheaf.{u + 1} F₁).obj ⟨T⟩ := ULift.up (Discrete.mk x)
  change ({ fst := Discrete.mk (φ.app T x), snd := Discrete.mk (φ.app T x), iso := Iso.refl _ } :
      CategoricalPullback
        (CategoryTheory.ULift.upFunctor ⋙ (q₂.app ⟨T⟩).toFunctor)
        (CategoryTheory.ULift.upFunctor ⋙ (q₂.app ⟨T⟩).toFunctor)) =
    { fst := Discrete.mk (φ.app T x), snd := Discrete.mk (φ.app T x),
      iso := (αT.app x').symm ≪≫
        (R.app ⟨T⟩).toFunctor.mapIso (Iso.refl _) ≪≫ αT.app x' }
  congr 1
  apply Iso.ext
  have hmap : (R.app ⟨T⟩).toFunctor.map (𝟙 ((q₁.app ⟨T⟩).toFunctor.obj x')) =
      𝟙 (((q₁ ≫ R).app ⟨T⟩).toFunctor.obj x') := CategoryTheory.Functor.map_id _ _
  change 𝟙 _ = (αT.app x').inv ≫
      (R.app ⟨T⟩).toFunctor.map (𝟙 ((q₁.app ⟨T⟩).toFunctor.obj x')) ≫ (αT.app x').hom
  rw [hmap, Category.id_comp, Iso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
/-- Composition criterion for `twoFibrePresheafMap` from pointwise coherence. -/
private theorem twoFibrePresheafMap_comp_eq {F₁ F₂ F₃ : SchemePresheaf.{u}}
    {Z₁ Z₂ Z₃ : SchPseudofunctor.{u}}
    {q₁ : Pseudofunctor.ofPresheaf.{u + 1} F₁ ⟶ Z₁}
    {q₂ : Pseudofunctor.ofPresheaf.{u + 1} F₂ ⟶ Z₂}
    {q₃ : Pseudofunctor.ofPresheaf.{u + 1} F₃ ⟶ Z₃}
    (φ₁ : F₁ ⟶ F₂) (φ₂ : F₂ ⟶ F₃) (φ₁₂ : F₁ ⟶ F₃) (hφ : φ₁₂ = φ₁ ≫ φ₂)
    (R₁ : Z₁ ⟶ Z₂) (R₂ : Z₂ ⟶ Z₃) (R₁₂ : Z₁ ⟶ Z₃)
    (α₁ : q₁ ≫ R₁ ≅ HodgeAtoms.Stack.ofPresheafHom φ₁ ≫ q₂)
    (α₂ : q₂ ≫ R₂ ≅ HodgeAtoms.Stack.ofPresheafHom φ₂ ≫ q₃)
    (α₁₂ : q₁ ≫ R₁₂ ≅ HodgeAtoms.Stack.ofPresheafHom φ₁₂ ≫ q₃)
    (hRobj : ∀ (T : Scheme.{u}ᵒᵖ) (z : Z₁.obj ⟨T⟩),
      (R₁₂.app ⟨T⟩).toFunctor.obj z = (R₂.app ⟨T⟩).toFunctor.obj ((R₁.app ⟨T⟩).toFunctor.obj z))
    (hRmap : ∀ (T : Scheme.{u}ᵒᵖ) {z₁ z₂ : Z₁.obj ⟨T⟩} (m : z₁ ⟶ z₂),
      (R₁₂.app ⟨T⟩).toFunctor.map m ≫ eqToHom (hRobj T z₂) =
        eqToHom (hRobj T z₁) ≫ (R₂.app ⟨T⟩).toFunctor.map ((R₁.app ⟨T⟩).toFunctor.map m))
    (hcoh : ∀ (T : Scheme.{u}ᵒᵖ) (x : F₁.obj T),
      (α₁₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (q₃.app ⟨T⟩).toFunctor.map
          (homOfEq F₃ (T := T.unop)
            (M := ULift.up (Discrete.mk (φ₁₂.app T x)))
            (N := ULift.up (Discrete.mk (φ₂.app T (φ₁.app T x))))
            (congrFun (congrArg (fun g => (g : _ → _)) (congrArg (fun k => k.app T) hφ)) x)) =
      eqToHom (hRobj T ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) ≫
        (R₂.app ⟨T⟩).toFunctor.map ((α₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫
          (α₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T x)))) :
    twoFibrePresheafMap φ₁₂ R₁₂ α₁₂ =
      twoFibrePresheafMap φ₁ R₁ α₁ ≫ twoFibrePresheafMap φ₂ R₂ α₂ := by
  ext T p
  let eRS (x : F₁.obj T) : (Pseudofunctor.ofPresheaf.{u + 1} F₃).obj ⟨T⟩ :=
    ULift.up (Discrete.mk (φ₁₂.app T x))
  let eSR (x : F₁.obj T) : (Pseudofunctor.ofPresheaf.{u + 1} F₃).obj ⟨T⟩ :=
    ULift.up (Discrete.mk (φ₂.app T (φ₁.app T x)))
  let mComp (x : F₁.obj T) : eRS x ⟶ eSR x :=
    homOfEq F₃ (T := T.unop) (M := eRS x) (N := eSR x)
      (congrFun (congrArg (fun g => (g : _ → _)) (congrArg (fun k => k.app T) hφ)) x)
  let c₁ : CategoricalPullback (q₃.app ⟨T⟩).toFunctor (q₃.app ⟨T⟩).toFunctor :=
    ⟨eRS p.fst.as, eRS p.snd.as,
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₁₂ ⟨T⟩)).app (ULift.up p.fst)).symm ≪≫
        (R₁₂.app ⟨T⟩).toFunctor.mapIso p.iso ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₁₂ ⟨T⟩)).app (ULift.up p.snd)⟩
  let c₂ : CategoricalPullback (q₃.app ⟨T⟩).toFunctor (q₃.app ⟨T⟩).toFunctor :=
    ⟨eSR p.fst.as, eSR p.snd.as,
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₂ ⟨T⟩)).app
        (ULift.up (Discrete.mk (φ₁.app T p.fst.as)))).symm ≪≫
        (R₂.app ⟨T⟩).toFunctor.mapIso
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₁ ⟨T⟩)).app (ULift.up p.fst)).symm ≪≫
            (R₁.app ⟨T⟩).toFunctor.mapIso p.iso ≪≫
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₁ ⟨T⟩)).app (ULift.up p.snd)) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₂ ⟨T⟩)).app
          (ULift.up (Discrete.mk (φ₁.app T p.snd.as)))⟩
  have hhom : c₁ ⟶ c₂ :=
    { fst := mComp p.fst.as
      snd := mComp p.snd.as
      w := by
        have h1 := hcoh T p.fst.as
        have h2 := hcoh T p.snd.as
        have hα12 : (α₁₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
            (α₁₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) = 𝟙 _ :=
          congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst)) α₁₂.inv_hom_id
        have hα1 : (α₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
            (α₁.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) = 𝟙 _ :=
          congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst)) α₁.hom_inv_id
        have hα2 : (α₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T p.fst.as))) ≫
            (α₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T p.fst.as))) = 𝟙 _ :=
          congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app
            (ULift.up (Discrete.mk (φ₁.app T p.fst.as)))) α₂.hom_inv_id
        have hα1' :
            (R₂.app ⟨T⟩).toFunctor.map ((α₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst)) ≫
              (R₂.app ⟨T⟩).toFunctor.map ((α₁.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst)) =
            𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp]
          exact (congrArg (R₂.app ⟨T⟩).toFunctor.map hα1).trans (CategoryTheory.Functor.map_id _ _)
        have h1' : (q₃.app ⟨T⟩).toFunctor.map (mComp p.fst.as) ≫
            (α₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T p.fst.as))) ≫
              (R₂.app ⟨T⟩).toFunctor.map ((α₁.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst)) =
            (α₁₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
              eqToHom (hRobj T ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.fst))) := by
          calc
            _ = ((α₁₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
                  (α₁₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst)) ≫
                  (q₃.app ⟨T⟩).toFunctor.map (mComp p.fst.as) ≫
                  (α₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T p.fst.as))) ≫
                    (R₂.app ⟨T⟩).toFunctor.map ((α₁.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst)) := by
              rw [hα12, Category.id_comp]
            _ = (α₁₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
                  ((α₁₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
                    (q₃.app ⟨T⟩).toFunctor.map (mComp p.fst.as)) ≫
                  (α₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T p.fst.as))) ≫
                    (R₂.app ⟨T⟩).toFunctor.map ((α₁.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst)) := by
              simp only [Category.assoc]
            _ = (α₁₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
                  (eqToHom (hRobj T ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.fst))) ≫
                    (R₂.app ⟨T⟩).toFunctor.map ((α₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst)) ≫
                      (α₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T p.fst.as)))) ≫
                  (α₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T p.fst.as))) ≫
                    (R₂.app ⟨T⟩).toFunctor.map ((α₁.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst)) := by
              rw [h1]
            _ = _ := by
              simp only [Category.assoc]
              rw [← Category.assoc ((α₂.hom.as.app ⟨T⟩).toNatTrans.app _), hα2, Category.id_comp,
                hα1']
              exact congrArg ((α₁₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫ ·)
                (Category.comp_id _)
        have hRiso := hRmap T p.iso.hom
        change (q₃.app ⟨T⟩).toFunctor.map (mComp p.fst.as) ≫ c₂.iso.hom =
          c₁.iso.hom ≫ (q₃.app ⟨T⟩).toFunctor.map (mComp p.snd.as)
        dsimp only [c₁, c₂, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        have hα1h (y : (Pseudofunctor.ofPresheaf.{u + 1} F₁).obj ⟨T⟩) :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₁ ⟨T⟩)).app y).hom =
              (α₁.hom.as.app ⟨T⟩).toNatTrans.app y := by
          simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        have hα1i (y : (Pseudofunctor.ofPresheaf.{u + 1} F₁).obj ⟨T⟩) :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₁ ⟨T⟩)).app y).inv =
              (α₁.inv.as.app ⟨T⟩).toNatTrans.app y := by
          simp only [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        have hα2h (y : (Pseudofunctor.ofPresheaf.{u + 1} F₂).obj ⟨T⟩) :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₂ ⟨T⟩)).app y).hom =
              (α₂.hom.as.app ⟨T⟩).toNatTrans.app y := by
          simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        have hα2i (y : (Pseudofunctor.ofPresheaf.{u + 1} F₂).obj ⟨T⟩) :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₂ ⟨T⟩)).app y).inv =
              (α₂.inv.as.app ⟨T⟩).toNatTrans.app y := by
          simp only [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        have hα12h (y : (Pseudofunctor.ofPresheaf.{u + 1} F₁).obj ⟨T⟩) :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₁₂ ⟨T⟩)).app y).hom =
              (α₁₂.hom.as.app ⟨T⟩).toNatTrans.app y := by
          simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        have hα12i (y : (Pseudofunctor.ofPresheaf.{u + 1} F₁).obj ⟨T⟩) :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₁₂ ⟨T⟩)).app y).inv =
              (α₁₂.inv.as.app ⟨T⟩).toNatTrans.app y := by
          simp only [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        rw [hα1i, hα1h, hα2i, hα2h, hα12i, hα12h]
        calc
          _ = ((q₃.app ⟨T⟩).toFunctor.map (mComp p.fst.as) ≫
                (α₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T p.fst.as))) ≫
                  (R₂.app ⟨T⟩).toFunctor.map ((α₁.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst))) ≫
                (R₂.app ⟨T⟩).toFunctor.map ((R₁.app ⟨T⟩).toFunctor.map p.iso.hom) ≫
                  (R₂.app ⟨T⟩).toFunctor.map ((α₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.snd)) ≫
                    (α₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T p.snd.as))) := by
            simp only [Category.assoc]
          _ = (α₁₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
                (eqToHom (hRobj T ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.fst))) ≫
                  (R₂.app ⟨T⟩).toFunctor.map ((R₁.app ⟨T⟩).toFunctor.map p.iso.hom)) ≫
                  (R₂.app ⟨T⟩).toFunctor.map ((α₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.snd)) ≫
                    (α₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T p.snd.as))) := by
            rw [h1']
            simp only [Category.assoc]
          _ = (α₁₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
                ((R₁₂.app ⟨T⟩).toFunctor.map p.iso.hom ≫
                  eqToHom (hRobj T ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)))) ≫
                  (R₂.app ⟨T⟩).toFunctor.map ((α₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.snd)) ≫
                    (α₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T p.snd.as))) := by
            rw [← hRiso]
          _ = (α₁₂.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
                (R₁₂.app ⟨T⟩).toFunctor.map p.iso.hom ≫
                  (eqToHom (hRobj T ((q₁.app ⟨T⟩).toFunctor.obj (ULift.up p.snd))) ≫
                    (R₂.app ⟨T⟩).toFunctor.map ((α₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.snd)) ≫
                      (α₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (φ₁.app T p.snd.as)))) := by
            simp only [Category.assoc]
          _ = _ := by
            rw [← h2] }
  have heq := categoricalPullbackULift_eq_of_hom hhom
  exact congrArg (fun c : CategoricalPullback (q₃.app ⟨T⟩).toFunctor (q₃.app ⟨T⟩).toFunctor =>
    (⟨c.fst.down, c.snd.down, c.iso⟩ :
      CategoricalPullback
        (CategoryTheory.ULift.upFunctor ⋙ (q₃.app ⟨T⟩).toFunctor)
        (CategoryTheory.ULift.upFunctor ⋙ (q₃.app ⟨T⟩).toFunctor))) heq

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise comparison isomorphism defining `smoothAtlasLevelMap`. -/
private def smoothAtlasLevelMapAppIso {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (I : Type) (W : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
        (relativeCechPowerHom I aB.map)) ≫
      (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)).app W ≅
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
        (relativeCechPowerHom I aB.map) ≫
      relativeCechPowerHom I (SchemeMap k)) ≫
      (relativeCechPowerHom I aS.map)).app W := by
  rcases W with ⟨W⟩
  refine Cat.Hom.isoMk (NatIso.ofComponents (fun x =>
    { hom := fun i =>
        (h.app ⟨W⟩).toFunctor.map (x.iso.hom i) ≫
          (comm.inv.as.app ⟨W⟩).toNatTrans.app (x.snd i)
      inv := fun i =>
        (comm.hom.as.app ⟨W⟩).toNatTrans.app (x.snd i) ≫
          (h.app ⟨W⟩).toFunctor.map (x.iso.inv i)
      hom_inv_id := by
        funext i
        change ((h.app ⟨W⟩).toFunctor.map (x.iso.hom i) ≫
          (comm.inv.as.app ⟨W⟩).toNatTrans.app (x.snd i)) ≫
          ((comm.hom.as.app ⟨W⟩).toNatTrans.app (x.snd i) ≫
            (h.app ⟨W⟩).toFunctor.map (x.iso.inv i)) = 𝟙 _
        have hci : (comm.inv.as.app ⟨W⟩).toNatTrans.app (x.snd i) ≫
            (comm.hom.as.app ⟨W⟩).toNatTrans.app (x.snd i) = 𝟙 _ :=
          congrArg (fun m => (m.as.app ⟨W⟩).toNatTrans.app (x.snd i)) comm.inv_hom_id
        rw [Category.assoc, ← Category.assoc ((comm.inv.as.app ⟨W⟩).toNatTrans.app _),
          hci, Category.id_comp, ← CategoryTheory.Functor.map_comp]
        have hcomp : x.iso.hom i ≫ x.iso.inv i = 𝟙 x.fst := congrFun x.iso.hom_inv_id i
        erw [hcomp, CategoryTheory.Functor.map_id]
      inv_hom_id := by
        funext i
        change ((comm.hom.as.app ⟨W⟩).toNatTrans.app (x.snd i) ≫
          (h.app ⟨W⟩).toFunctor.map (x.iso.inv i)) ≫
          ((h.app ⟨W⟩).toFunctor.map (x.iso.hom i) ≫
            (comm.inv.as.app ⟨W⟩).toNatTrans.app (x.snd i)) = 𝟙 _
        have hch : (comm.hom.as.app ⟨W⟩).toNatTrans.app (x.snd i) ≫
            (comm.inv.as.app ⟨W⟩).toNatTrans.app (x.snd i) = 𝟙 _ :=
          congrArg (fun m => (m.as.app ⟨W⟩).toNatTrans.app (x.snd i)) comm.hom_inv_id
        rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc]
        have hcomp : x.iso.inv i ≫ x.iso.hom i = 𝟙 _ := congrFun x.iso.inv_hom_id i
        erw [hcomp, CategoryTheory.Functor.map_id, Category.id_comp, hch] })
    (by
      intro x y φ
      funext i
      have hw : φ.fst ≫ y.iso.hom i = x.iso.hom i ≫ (aB.map.app ⟨W⟩).toFunctor.map (φ.snd i) :=
        congrFun φ.w i
      have hc := (comm.inv.as.app ⟨W⟩).toNatTrans.naturality (φ.snd i)
      change (h.app ⟨W⟩).toFunctor.map φ.fst ≫
          (h.app ⟨W⟩).toFunctor.map (y.iso.hom i) ≫
            (comm.inv.as.app ⟨W⟩).toNatTrans.app (y.snd i) =
        ((h.app ⟨W⟩).toFunctor.map (x.iso.hom i) ≫
            (comm.inv.as.app ⟨W⟩).toNatTrans.app (x.snd i)) ≫
          (aS.map.app ⟨W⟩).toFunctor.map (((SchemeMap k).app ⟨W⟩).toFunctor.map (φ.snd i))
      rw [← CategoryTheory.Functor.map_comp_assoc, hw, CategoryTheory.Functor.map_comp_assoc, Category.assoc]
      exact congrArg ((h.app ⟨W⟩).toFunctor.map (x.iso.hom i) ≫ ·) hc))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the comparison 2-cell defining `smoothAtlasLevelMap`. -/
private theorem smoothAtlasLevelMap_e_naturality {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (I : Type) {W W' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : W ⟶ W') :
    let α₁ := (𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor
    let β₁ := relativeCechPowerHom I aB.map
    let α₂ := h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor
    let β₂ := relativeCechPowerHom I aS.map
    let a := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α₁ β₁
    let b := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α₁ β₁ ≫
      relativeCechPowerHom I (SchemeMap k)
    ((TauCeti.Stack.twoFiberProduct.{u + 1, u} α₁ β₁).map f ◁
        (smoothAtlasLevelMapAppIso h aS aB k comm I W').hom) ≫
        ((b ≫ β₂).naturality f).hom =
      ((a ≫ α₂).naturality f).hom ≫
        ((smoothAtlasLevelMapAppIso h aS aB k comm I W).hom ▷
          (S.toSchPseudofunctor.comp (catPower I)).map f) := by
  intro α₁ β₁ α₂ β₂ a b
  rcases W with ⟨W⟩
  rcases W' with ⟨W'⟩
  rcases f with ⟨f⟩
  ext x
  funext i
  have hx := congrFun (twoFibreProduct_map_obj_iso_hom.{u, u + 1} α₁ β₁ f x) i
  have hx' : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} α₁ β₁).map f.toLoc).toFunctor.obj x).iso.hom i =
      (B.toSchPseudofunctor.map f.toLoc).toFunctor.map (x.iso.hom i) ≫
        (aB.map.naturality f.toLoc).inv.toNatTrans.app (x.snd i) := by
    change _ = (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
      (B.toSchPseudofunctor.map f.toLoc).toFunctor.map (x.iso.hom i) ≫
      (aB.map.naturality f.toLoc).inv.toNatTrans.app (x.snd i) at hx
    simpa only [Category.id_comp] using hx
  have hcomm := congrArg (fun m => m.toNatTrans.app (x.snd i)) (comm.inv.as.naturality f.toLoc)
  have hcomm' :
      (h.app ⟨W'⟩).toFunctor.map ((aB.map.naturality f.toLoc).hom.toNatTrans.app (x.snd i)) ≫
          (h.naturality f.toLoc).hom.toNatTrans.app ((aB.map.app ⟨W⟩).toFunctor.obj (x.snd i)) ≫
            (S.toSchPseudofunctor.map f.toLoc).toFunctor.map ((comm.inv.as.app ⟨W⟩).toNatTrans.app (x.snd i)) =
        (comm.inv.as.app ⟨W'⟩).toNatTrans.app
            (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj aB.U)).map f.toLoc).toFunctor.obj (x.snd i)) ≫
          (aS.map.app ⟨W'⟩).toFunctor.map (((SchemeMap k).naturality f.toLoc).hom.toNatTrans.app (x.snd i)) ≫
            (aS.map.naturality f.toLoc).hom.toNatTrans.app (((SchemeMap k).app ⟨W⟩).toFunctor.obj (x.snd i)) := by
    have hc : ((aB.map ≫ h : (schemeStack aB.U).toSchPseudofunctor ⟶ S.toSchPseudofunctor).naturality f.toLoc).hom.toNatTrans.app (x.snd i) ≫
          (S.toSchPseudofunctor.map f.toLoc).toFunctor.map ((comm.inv.as.app ⟨W⟩).toNatTrans.app (x.snd i)) =
        (comm.inv.as.app ⟨W'⟩).toNatTrans.app
            (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj aB.U)).map f.toLoc).toFunctor.obj (x.snd i)) ≫
          ((SchemeMap k ≫ aS.map : (schemeStack aB.U).toSchPseudofunctor ⟶ S.toSchPseudofunctor).naturality f.toLoc).hom.toNatTrans.app (x.snd i) := by
      simpa [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] using hcomm.symm
    simpa [Pseudofunctor.StrongTrans.comp_naturality_hom_app, Category.assoc] using hc
  have hhnat : (h.app ⟨W'⟩).toFunctor.map ((B.toSchPseudofunctor.map f.toLoc).toFunctor.map (x.iso.hom i)) ≫
      (h.naturality f.toLoc).hom.toNatTrans.app ((aB.map.app ⟨W⟩).toFunctor.obj (x.snd i)) =
      (h.naturality f.toLoc).hom.toNatTrans.app x.fst ≫
        (S.toSchPseudofunctor.map f.toLoc).toFunctor.map ((h.app ⟨W⟩).toFunctor.map (x.iso.hom i)) :=
    (h.naturality f.toLoc).hom.toNatTrans.naturality (x.iso.hom i)
  have haBinv : (aB.map.naturality f.toLoc).inv.toNatTrans.app (x.snd i) ≫
      (aB.map.naturality f.toLoc).hom.toNatTrans.app (x.snd i) = 𝟙 _ :=
    congrArg (fun m => m.toNatTrans.app (x.snd i)) (aB.map.naturality f.toLoc).inv_hom_id
  have hb_nat : ((b.naturality f.toLoc).hom.toNatTrans.app x) i =
      ((SchemeMap k).naturality f.toLoc).hom.toNatTrans.app (x.snd i) := by
    simp only [b, Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      relativeCechPowerHom, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      NatIso.pi_hom, Cat.Hom.toNatIso_hom, TauCeti.Stack.twoFiberProduct.snd]
    change ((((SchemeMap k).app ⟨W'⟩).toFunctor.map (𝟙 _)) ≫
      ((SchemeMap k).naturality f.toLoc).hom.toNatTrans.app (x.snd i)) = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hα2_nat : ((α₂.naturality f.toLoc).hom.toNatTrans.app x.fst) i =
      (h.naturality f.toLoc).hom.toNatTrans.app x.fst := by
    simp only [α₂, Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      relativeCechPowerDiagonal, Iso.refl_hom]
    change (h.naturality f.toLoc).hom.toNatTrans.app x.fst ≫ 𝟙 _ = _
    exact Category.comp_id _
  have hβ2_nat : ((β₂.naturality f.toLoc).hom.toNatTrans.app ((b.app ⟨W⟩).toFunctor.obj x)) i =
      (aS.map.naturality f.toLoc).hom.toNatTrans.app (((SchemeMap k).app ⟨W⟩).toFunctor.obj (x.snd i)) := rfl
  have ha_nat : (a.naturality f.toLoc).hom.toNatTrans.app x = 𝟙 _ := rfl
  simp only [smoothAtlasLevelMapAppIso, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app, Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app]
  change ((h.app ⟨W'⟩).toFunctor.map
        ((((TauCeti.Stack.twoFiberProduct.{u + 1, u} α₁ β₁).map f.toLoc).toFunctor.obj x).iso.hom i) ≫
      (comm.inv.as.app ⟨W'⟩).toNatTrans.app
        (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj aB.U)).map f.toLoc).toFunctor.obj (x.snd i))) ≫
      ((aS.map.app ⟨W'⟩).toFunctor.map (((b.naturality f.toLoc).hom.toNatTrans.app x) i) ≫
        ((β₂.naturality f.toLoc).hom.toNatTrans.app ((b.app ⟨W⟩).toFunctor.obj x)) i) =
    (((h.app ⟨W'⟩).toFunctor.map ((a.naturality f.toLoc).hom.toNatTrans.app x) ≫
        ((α₂.naturality f.toLoc).hom.toNatTrans.app x.fst) i)) ≫
      (S.toSchPseudofunctor.map f.toLoc).toFunctor.map
        ((h.app ⟨W⟩).toFunctor.map (x.iso.hom i) ≫ (comm.inv.as.app ⟨W⟩).toNatTrans.app (x.snd i))
  rw [hb_nat, hβ2_nat, ha_nat, hα2_nat]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hx', CategoryTheory.Functor.map_comp, Category.assoc, ← hcomm',
    ← Category.assoc ((h.app ⟨W'⟩).toFunctor.map ((aB.map.naturality f.toLoc).inv.toNatTrans.app _)),
    ← CategoryTheory.Functor.map_comp, haBinv, CategoryTheory.Functor.map_id,
    Category.id_comp, ← Category.assoc, hhnat, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Canonical strong transformation from the source Čech level of `aB` over `B`
to the relative Čech level `B ×_S V_I`, induced by the atlas map `k` and comparison `comm`. -/
private def smoothAtlasLevelMap {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (I : Type) :
    relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 B.toSchPseudofunctor) aB.map ⟶
      relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map := by
  dsimp only [relativeCechLevel]
  exact TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
    (relativeCechPowerHom I aS.map)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
      (relativeCechPowerHom I aB.map))
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
      (relativeCechPowerHom I aB.map) ≫ relativeCechPowerHom I (SchemeMap k))
    (Pseudofunctor.StrongTrans.isoMk
      (smoothAtlasLevelMapAppIso h aS aB k comm I)
      (fun {_ _} f => smoothAtlasLevelMap_e_naturality h aS aB k comm I f))

/-- The naturality isomorphism of `smoothAtlasLevelMap` acts as the identity on the first
factor (`B`). -/
private theorem smoothAtlasLevelMap_naturality_fst {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (I : Type) {W W' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : W ⟶ W')
    (z : (relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 B.toSchPseudofunctor) aB.map).obj W) :
    (((smoothAtlasLevelMap h aS aB k comm I).naturality f).hom.toNatTrans.app z).fst =
      𝟙 ((B.toSchPseudofunctor.map f).toFunctor.obj z.fst) := rfl

/-- `smoothAtlasLevelMap` preserves the first-factor component of objects. -/
private theorem smoothAtlasLevelMap_obj_fst {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (I : Type) (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (z : (relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 B.toSchPseudofunctor) aB.map).obj W) :
    (((smoothAtlasLevelMap h aS aB k comm I).app W).toFunctor.obj z).fst = z.fst := rfl

/-- `smoothAtlasLevelMap` preserves the first-factor component of morphisms. -/
private theorem smoothAtlasLevelMap_map_fst {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (I : Type) (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {a b : (relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 B.toSchPseudofunctor) aB.map).obj W}
    (m : a ⟶ b) :
    (((smoothAtlasLevelMap h aS aB k comm I).app W).toFunctor.map m).fst = m.fst := rfl

/-- The canonical map from the `n`-th represented Čech space `U_n` to `B ×_S V_n`. -/
private def smoothAtlasCechQ {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (n : SemiSimplexCategoryᵒᵖ) :
    Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj n).obj ⟶
      relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) h aS.map :=
  (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
      (stackIdentity_isRepresentable B) aB n).1.2.inv ≫
    smoothAtlasLevelMap h aS aB k comm (Fin (n.unop.len + 1))

/-- Underlying reindexing function on finite vertex sets for a morphism in `SemiSimplexCategoryᵒᵖ`. -/
private def semiSimplexFinMap {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) :
    Fin (j.unop.len + 1) → Fin (i.unop.len + 1) :=
  fun m => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop m

/-- `semiSimplexFinMap` sends the identity in `SemiSimplexCategoryᵒᵖ` to `id`. -/
private theorem semiSimplexFinMap_id (n : SemiSimplexCategoryᵒᵖ) :
    semiSimplexFinMap (𝟙 n) = id := by
  funext m
  exact ConcreteCategory.congr_hom
    ((SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map_id n.unop) m

/-- `semiSimplexFinMap` sends composition in `SemiSimplexCategoryᵒᵖ` to function composition. -/
private theorem semiSimplexFinMap_comp {i j l : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (s : j ⟶ l) :
    semiSimplexFinMap (r ≫ s) = semiSimplexFinMap r ∘ semiSimplexFinMap s := by
  funext m
  exact ConcreteCategory.congr_hom
    ((SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map_comp s.unop r.unop) m

/-- The presheaf map of `representedSmoothCech` along a face map `r` is the strictified
reindexing morphism on the source Čech level. -/
private theorem representedSmoothCech_map_hom_eq {B : StackInGroupoids.{u}}
    (hB : IsAlgebraicStack B) (aB : SmoothAtlas B.toSchPseudofunctor)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) :
    ((representedSmoothCech B hB aB).map r).hom =
      homOfStrongTrans
        ((relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
            (stackIdentity_isRepresentable B) aB i).1.2.inv ≫
          relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r)
            (𝟙 B.toSchPseudofunctor) aB.map ≫
          (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
            (stackIdentity_isRepresentable B) aB j).1.2.hom) := rfl

attribute [local irreducible] semiSimplexFinMap

/-- Reindexing a relative Čech level along `rs = r ∘ s` agrees on objects with iterated reindexing. -/
private theorem relativeCechReindex_comp_obj {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ G) (t : H ⟶ G)
    {I J L : Type} (r : J → I) (s : L → J) (rs : L → I) (hrs : rs = r ∘ s)
    (T : Scheme.{u}ᵒᵖ) (z : (relativeCechLevel.{u + 1, u, u, u + 1} I f t).obj ⟨T⟩) :
    ((relativeCechReindex.{u + 1, u, u, u + 1} rs f t).app ⟨T⟩).toFunctor.obj z =
    ((relativeCechReindex.{u + 1, u, u, u + 1} s f t).app ⟨T⟩).toFunctor.obj
      (((relativeCechReindex.{u + 1, u, u, u + 1} r f t).app ⟨T⟩).toFunctor.obj z) := by
  subst hrs; rfl

/-- The `eqToHom` for `relativeCechReindex_comp_obj` is the identity on the first factor. -/
private theorem relativeCechReindex_comp_obj_eqToHom_fst {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ G) (t : H ⟶ G)
    {I J L : Type} (r : J → I) (s : L → J) (rs : L → I) (hrs : rs = r ∘ s)
    (T : Scheme.{u}ᵒᵖ) (z : (relativeCechLevel.{u + 1, u, u, u + 1} I f t).obj ⟨T⟩) :
    (eqToHom (relativeCechReindex_comp_obj f t r s rs hrs T z)).fst = 𝟙 z.fst := by
  subst hrs; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing a relative Čech level along `rs = r ∘ s` agrees on morphisms with iterated reindexing. -/
private theorem relativeCechReindex_comp_map {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ G) (t : H ⟶ G)
    {I J L : Type} (r : J → I) (s : L → J) (rs : L → I) (hrs : rs = r ∘ s)
    (T : Scheme.{u}ᵒᵖ) {z₁ z₂ : (relativeCechLevel.{u + 1, u, u, u + 1} I f t).obj ⟨T⟩}
    (m : z₁ ⟶ z₂) :
    ((relativeCechReindex.{u + 1, u, u, u + 1} rs f t).app ⟨T⟩).toFunctor.map m ≫
      eqToHom (relativeCechReindex_comp_obj f t r s rs hrs T z₂) =
    eqToHom (relativeCechReindex_comp_obj f t r s rs hrs T z₁) ≫
      ((relativeCechReindex.{u + 1, u, u, u + 1} s f t).app ⟨T⟩).toFunctor.map
        (((relativeCechReindex.{u + 1, u, u, u + 1} r f t).app ⟨T⟩).toFunctor.map m) := by
  subst hrs
  have h1 : eqToHom (relativeCechReindex_comp_obj f t r s (r ∘ s) rfl T z₁) = 𝟙 _ := by
    apply CategoricalPullback.hom_ext
    · rfl
    · funext l; rfl
  have h2 : eqToHom (relativeCechReindex_comp_obj f t r s (r ∘ s) rfl T z₂) = 𝟙 _ := by
    apply CategoricalPullback.hom_ext
    · rfl
    · funext l; rfl
  rw [h1, h2, Category.comp_id, Category.id_comp]
  apply CategoricalPullback.hom_ext
  · rfl
  · funext l; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every fibre of a represented source Čech level is a thin category. -/
private theorem sourceCechLevel_isThin {B : StackInGroupoids.{u}}
    (hB : IsAlgebraicStack B) (aB : SmoothAtlas B.toSchPseudofunctor)
    (n : SemiSimplexCategoryᵒᵖ) (T : Scheme.{u}ᵒᵖ) :
    Quiver.IsThin
      ((relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1))
        (𝟙 B.toSchPseudofunctor) aB.map).obj ⟨T⟩) := by
  let rep := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB n).1.2
  intro a b
  constructor
  intro f₁ f₂
  have heq : (rep.hom.app ⟨T⟩).toFunctor.map f₁ = (rep.hom.app ⟨T⟩).toFunctor.map f₂ :=
    Subsingleton.elim _ _
  let unit := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp rep.unit ⟨T⟩)
  have h1 := unit.hom.naturality f₁
  have h2 := unit.hom.naturality f₂
  change f₁ ≫ (unit.app b).hom =
    (unit.app a).hom ≫ (rep.inv.app ⟨T⟩).toFunctor.map ((rep.hom.app ⟨T⟩).toFunctor.map f₁) at h1
  change f₂ ≫ (unit.app b).hom =
    (unit.app a).hom ≫ (rep.inv.app ⟨T⟩).toFunctor.map ((rep.hom.app ⟨T⟩).toFunctor.map f₂) at h2
  rw [← cancel_mono (unit.app b).hom, h1, h2, heq]

/-- Composition of presheaf maps in `representedSmoothCech`. -/
private theorem representedSmoothCech_map_comp {B : StackInGroupoids.{u}}
    (hB : IsAlgebraicStack B) (aB : SmoothAtlas B.toSchPseudofunctor)
    {i j l : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (s : j ⟶ l) :
    ((representedSmoothCech B hB aB).map (r ≫ s)).hom =
      ((representedSmoothCech B hB aB).map r).hom ≫
        ((representedSmoothCech B hB aB).map s).hom :=
  congrArg (·.hom) ((representedSmoothCech B hB aB).map_comp r s)

set_option backward.isDefEq.respectTransparency false in
/-- Direct canonical comparison isomorphism on the source Čech level via `repJ.unit`. -/
private def smoothAtlasSourceUnitIso {B : StackInGroupoids.{u}}
    (hB : IsAlgebraicStack B) (aB : SmoothAtlas B.toSchPseudofunctor)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) :
    (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
        (stackIdentity_isRepresentable B) aB i).1.2.inv ≫
      relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r)
        (𝟙 B.toSchPseudofunctor) aB.map ≅
    HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
      (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
        (stackIdentity_isRepresentable B) aB j).1.2.inv := by
  let repI := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB i).1.2
  let repJ := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB j).1.2
  let R_L := relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r)
    (𝟙 B.toSchPseudofunctor) aB.map
  refine Pseudofunctor.StrongTrans.isoMk (fun W => by
    rcases W with ⟨T⟩
    have hthin := sourceCechLevel_isThin hB aB j T
    refine Cat.Hom.isoMk (NatIso.ofComponents (fun x =>
      let z' := (R_L.app ⟨T⟩).toFunctor.obj ((repI.inv.app ⟨T⟩).toFunctor.obj x)
      have heq : ((repJ.hom.app ⟨T⟩).toFunctor.obj z').down.as =
          (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom).app ⟨T⟩).toFunctor.obj x).down.as :=
        (congrFun (congrArg (fun k => (k.app T : _ → _))
          (representedSmoothCech_map_hom_eq hB aB r)) x.down.as).symm
      let ptIso : (repJ.hom.app ⟨T⟩).toFunctor.obj z' ≅
          ((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom).app ⟨T⟩).toFunctor.obj x :=
        { hom := homOfEq ((representedSmoothCech B hB aB).obj j).obj (T := T.unop) heq
          inv := homOfEq ((representedSmoothCech B hB aB).obj j).obj (T := T.unop) heq.symm
          hom_inv_id := Subsingleton.elim _ _
          inv_hom_id := Subsingleton.elim _ _ }
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp repJ.unit ⟨T⟩)).app z') ≪≫
        (repJ.inv.app ⟨T⟩).toFunctor.mapIso ptIso)
      (fun _ => @Subsingleton.elim _ (hthin _ _) _ _)))
    (fun {W W'} f => by
      rcases W with ⟨W⟩
      rcases W' with ⟨W'⟩
      ext x
      have hthin := sourceCechLevel_isThin hB aB j W'
      exact @Subsingleton.elim _ (hthin _ _) _ _)

/-- Projection of composition to the first factor in a relative Čech level fibre. -/
private theorem relativeCechLevel_comp_fst {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ G) (t : H ⟶ G) (I : Type) (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {a b c : (relativeCechLevel.{u + 1, u, u, u + 1} I f t).obj W}
    (m₁ : a ⟶ b) (m₂ : b ⟶ c) :
    (m₁ ≫ m₂).fst = m₁.fst ≫ m₂.fst := rfl

/-- Pointwise evaluation of `Pseudofunctor.StrongTrans.isoMk` on an object of a fibre. -/
private theorem strongTrans_isoMk_hom_app_val {F G : SchPseudofunctor.{u}}
    {η θ : F ⟶ G} (e : ∀ V, η.app V ≅ θ.app V)
    (hn : ∀ {W W'} (f : W ⟶ W'), (F.map f ◁ (e W').hom) ≫ (θ.naturality f).hom =
      (η.naturality f).hom ≫ ((e W).hom ▷ G.map f))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj V) :
    ((Pseudofunctor.StrongTrans.isoMk e hn).hom.as.app V).toNatTrans.app x =
      (e V).hom.toNatTrans.app x := by
  rw [Pseudofunctor.StrongTrans.isoMk_hom_as_app e hn]

/-- The naturality isomorphism of `relativeCechReindex` acts as the identity on the first factor. -/
private theorem relativeCechReindex_naturality_fst {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ G) (t : H ⟶ G) {I J : Type} (r : J → I)
    {W W' : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : W ⟶ W')
    (z : (relativeCechLevel.{u + 1, u, u, u + 1} I f t).obj W) :
    (((relativeCechReindex.{u + 1, u, u, u + 1} r f t).naturality u).hom.toNatTrans.app z).fst =
      𝟙 ((F.map u).toFunctor.obj z.fst) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- First-factor naturality of precomposing `smoothAtlasCechQ` with the represented Čech face map. -/
private theorem smoothAtlasCechQ_comp_naturality_fst {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j)
    {W W' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : W ⟶ W')
    (x : (Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj i).obj).obj W) :
    (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
        smoothAtlasCechQ h hB aS aB k comm j).naturality f).hom.toNatTrans.app x).fst =
    (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
        (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
          (stackIdentity_isRepresentable B) aB j).1.2.inv).naturality f).hom.toNatTrans.app x).fst := by
  let repJ := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB j).1.2
  have h1 : (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
        smoothAtlasCechQ h hB aS aB k comm j).naturality f).hom.toNatTrans.app x).fst =
      (((repJ.inv.app W').toFunctor.map
        (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom).naturality f).hom.toNatTrans.app x)).fst) ≫
      ((((repJ.inv.naturality f).hom.toNatTrans.app
        (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom).app W).toFunctor.obj x)).fst) ≫
        𝟙 ((B.toSchPseudofunctor.map f).toFunctor.obj
          (((repJ.inv.app W).toFunctor.obj
            (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom).app W).toFunctor.obj x)).fst))) := by
    simp only [smoothAtlasCechQ, Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      relativeCechLevel_comp_fst]
    exact congrArg₂ (· ≫ ·)
      (smoothAtlasLevelMap_map_fst h aS aB k comm (Fin (j.unop.len + 1)) W' _)
      (congrArg₂ (· ≫ ·)
        (smoothAtlasLevelMap_map_fst h aS aB k comm (Fin (j.unop.len + 1)) W' _)
        (smoothAtlasLevelMap_naturality_fst h aS aB k comm (Fin (j.unop.len + 1)) f _))
  have h2 : (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
        repJ.inv).naturality f).hom.toNatTrans.app x).fst =
      (((repJ.inv.app W').toFunctor.map
        (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom).naturality f).hom.toNatTrans.app x)).fst) ≫
      (((repJ.inv.naturality f).hom.toNatTrans.app
        (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom).app W).toFunctor.obj x)).fst) := by
    simp only [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    rfl
  exact h1.trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans h2.symm)

set_option backward.isDefEq.respectTransparency false in
/-- First-factor naturality of postcomposing `smoothAtlasCechQ` with `relativeCechReindex`. -/
private theorem smoothAtlasCechQ_reindex_naturality_fst {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j)
    {W W' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : W ⟶ W')
    (x : (Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj i).obj).obj W) :
    (((smoothAtlasCechQ h hB aS aB k comm i ≫
        relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map).naturality f).hom.toNatTrans.app x).fst =
    ((((relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
          (stackIdentity_isRepresentable B) aB i).1.2.inv ≫
        relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r)
          (𝟙 B.toSchPseudofunctor) aB.map).naturality f).hom.toNatTrans.app x).fst := by
  let repI := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB i).1.2
  have h1 : (((smoothAtlasCechQ h hB aS aB k comm i ≫
        relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map).naturality f).hom.toNatTrans.app x).fst =
      ((((repI.inv.naturality f).hom.toNatTrans.app x).fst ≫
        𝟙 ((B.toSchPseudofunctor.map f).toFunctor.obj ((repI.inv.app W).toFunctor.obj x).fst)) ≫
        𝟙 ((B.toSchPseudofunctor.map f).toFunctor.obj ((repI.inv.app W).toFunctor.obj x).fst)) := by
    simp only [smoothAtlasCechQ, Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      CategoryTheory.Functor.map_comp, relativeCechLevel_comp_fst]
    exact congrArg₂ (· ≫ ·)
      (congrArg₂ (· ≫ ·)
        (smoothAtlasLevelMap_map_fst h aS aB k comm (Fin (i.unop.len + 1)) W' _)
        (smoothAtlasLevelMap_naturality_fst h aS aB k comm (Fin (i.unop.len + 1)) f _))
      (relativeCechReindex_naturality_fst h aS.map (semiSimplexFinMap r) f _)
  have h2 : (((repI.inv ≫
        relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r)
          (𝟙 B.toSchPseudofunctor) aB.map).naturality f).hom.toNatTrans.app x).fst =
      (((repI.inv.naturality f).hom.toNatTrans.app x).fst ≫
        𝟙 ((B.toSchPseudofunctor.map f).toFunctor.obj ((repI.inv.app W).toFunctor.obj x).fst)) := by
    simp only [Pseudofunctor.StrongTrans.comp_naturality_hom_app, relativeCechLevel_comp_fst]
    exact congrArg₂ (· ≫ ·) rfl
      (relativeCechReindex_naturality_fst (𝟙 B.toSchPseudofunctor) aB.map (semiSimplexFinMap r) f _)
  exact h1.trans ((Category.comp_id _).trans h2.symm)

set_option backward.isDefEq.respectTransparency false in
/-- First-factor naturality equation of `smoothAtlasSourceUnitIso`. -/
private theorem smoothAtlasSourceUnitIso_naturality_fst {B : StackInGroupoids.{u}}
    (hB : IsAlgebraicStack B) (aB : SmoothAtlas B.toSchPseudofunctor)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j)
    {W W' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : W ⟶ W')
    (x : (Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj i).obj).obj W) :
    (((smoothAtlasSourceUnitIso hB aB r).hom.as.app W').toNatTrans.app
        (((Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj i).obj).map f).toFunctor.obj x)).fst ≫
      (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
        (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
          (stackIdentity_isRepresentable B) aB j).1.2.inv).naturality f).hom.toNatTrans.app x).fst =
    ((((relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
          (stackIdentity_isRepresentable B) aB i).1.2.inv ≫
        relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r)
          (𝟙 B.toSchPseudofunctor) aB.map).naturality f).hom.toNatTrans.app x).fst ≫
      (B.toSchPseudofunctor.map f).toFunctor.map
        ((((smoothAtlasSourceUnitIso hB aB r).hom.as.app W).toNatTrans.app x).fst) :=
  congrArg (fun φ => (φ.toNatTrans.app x).fst)
    ((smoothAtlasSourceUnitIso hB aB r).hom.as.naturality f)

/-- Objectwise agreement between reindexing `smoothAtlasCechQ` and applying `smoothAtlasLevelMap`
to the reindexed source Čech level. -/
private theorem smoothAtlasCechQ_reindex_obj {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj i).obj).obj V) :
    ((smoothAtlasCechQ h hB aS aB k comm i ≫
        relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map).app V).toFunctor.obj x =
    ((smoothAtlasLevelMap h aS aB k comm (Fin (j.unop.len + 1))).app V).toFunctor.obj
      ((((relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
        (stackIdentity_isRepresentable B) aB i).1.2.inv ≫
        relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r)
          (𝟙 B.toSchPseudofunctor) aB.map).app V).toFunctor.obj x) := rfl

/-- Objectwise agreement between applying `smoothAtlasLevelMap` after a face map on the source
and precomposing `smoothAtlasCechQ` with the represented Čech face map. -/
private theorem smoothAtlasCechQ_map_obj {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj i).obj).obj V) :
    ((smoothAtlasLevelMap h aS aB k comm (Fin (j.unop.len + 1))).app V).toFunctor.obj
      (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
        (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
          (stackIdentity_isRepresentable B) aB j).1.2.inv).app V).toFunctor.obj x) =
    ((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
        smoothAtlasCechQ h hB aS aB k comm j).app V).toFunctor.obj x := rfl

/-- Pointwise component isomorphism of `smoothAtlasReindexComparison` at a scheme `V`. -/
private def smoothAtlasReindexComparisonApp {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (V : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (smoothAtlasCechQ h hB aS aB k comm i ≫
        relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map).app V ≅
      (HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
        smoothAtlasCechQ h hB aS aB k comm j).app V :=
  let lJ := smoothAtlasLevelMap h aS aB k comm (Fin (j.unop.len + 1))
  let β := smoothAtlasSourceUnitIso hB aB r
  Cat.Hom.isoMk (@IsDiscrete.natIso _ _ _ _ (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _) _ _
    (fun x =>
    eqToIso (smoothAtlasCechQ_reindex_obj h hB aS aB k comm r V x) ≪≫
    (lJ.app V).toFunctor.mapIso
      { hom := (β.hom.as.app V).toNatTrans.app x
        inv := (β.inv.as.app V).toNatTrans.app x
        hom_inv_id := congrArg (fun m => (m.as.app V).toNatTrans.app x) β.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app V).toNatTrans.app x) β.inv_hom_id } ≪≫
    eqToIso (smoothAtlasCechQ_map_obj h hB aS aB k comm r V x)))

set_option backward.isDefEq.respectTransparency false in
/-- The first-factor component of `smoothAtlasReindexComparisonApp` agrees with that of
`smoothAtlasSourceUnitIso`. -/
private theorem smoothAtlasReindexComparisonApp_hom_fst {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj i).obj).obj V) :
    ((smoothAtlasReindexComparisonApp h hB aS aB k comm r V).hom.toNatTrans.app x).fst =
      (((smoothAtlasSourceUnitIso hB aB r).hom.as.app V).toNatTrans.app x).fst := by
  let lJ := smoothAtlasLevelMap h aS aB k comm (Fin (j.unop.len + 1))
  let β := smoothAtlasSourceUnitIso hB aB r
  have heval := @IsDiscrete.natIso_hom_app _ _ _ _ (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _)
    ((smoothAtlasCechQ h hB aS aB k comm i ≫
        relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map).app V).toFunctor
    ((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
        smoothAtlasCechQ h hB aS aB k comm j).app V).toFunctor
    (fun y =>
      eqToIso (smoothAtlasCechQ_reindex_obj h hB aS aB k comm r V y) ≪≫
      (lJ.app V).toFunctor.mapIso
        { hom := (β.hom.as.app V).toNatTrans.app y
          inv := (β.inv.as.app V).toNatTrans.app y
          hom_inv_id := congrArg (fun m => (m.as.app V).toNatTrans.app y) β.hom_inv_id
          inv_hom_id := congrArg (fun m => (m.as.app V).toNatTrans.app y) β.inv_hom_id } ≪≫
      eqToIso (smoothAtlasCechQ_map_obj h hB aS aB k comm r V y)) x
  have hfst := congrArg (·.fst) heval
  exact hfst.trans ((Category.id_comp _).trans (Category.comp_id _))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `smoothAtlasReindexComparisonApp`. -/
private theorem smoothAtlasReindexComparison_naturality {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j)
    {W W' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : W ⟶ W') :
    ((Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj i).obj).map f ◁
        (smoothAtlasReindexComparisonApp h hB aS aB k comm r W').hom) ≫
      ((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
        smoothAtlasCechQ h hB aS aB k comm j).naturality f).hom =
    ((smoothAtlasCechQ h hB aS aB k comm i ≫
      relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map).naturality f).hom ≫
      ((smoothAtlasReindexComparisonApp h hB aS aB k comm r W).hom ▷
        (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (j.unop.len + 1)) h aS.map).map f) := by
  ext x
  apply CategoricalPullback.hom_ext
  · have hL : (((((Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj i).obj).map f ◁
          (smoothAtlasReindexComparisonApp h hB aS aB k comm r W').hom) ≫
        ((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
          smoothAtlasCechQ h hB aS aB k comm j).naturality f).hom).toNatTrans.app x).fst) =
        (((smoothAtlasSourceUnitIso hB aB r).hom.as.app W').toNatTrans.app
          (((Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj i).obj).map f).toFunctor.obj x)).fst ≫
        (((HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
          (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
            (stackIdentity_isRepresentable B) aB j).1.2.inv).naturality f).hom.toNatTrans.app x).fst := by
      have h1 := smoothAtlasReindexComparisonApp_hom_fst h hB aS aB k comm r W'
        (((Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj i).obj).map f).toFunctor.obj x)
      have h2 := smoothAtlasCechQ_comp_naturality_fst h hB aS aB k comm r f x
      exact congrArg₂ (· ≫ ·) h1 h2
    have hR : (((((smoothAtlasCechQ h hB aS aB k comm i ≫
          relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map).naturality f).hom ≫
        ((smoothAtlasReindexComparisonApp h hB aS aB k comm r W).hom ▷
          (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (j.unop.len + 1)) h aS.map).map f)).toNatTrans.app x).fst) =
        ((((relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
            (stackIdentity_isRepresentable B) aB i).1.2.inv ≫
          relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r)
            (𝟙 B.toSchPseudofunctor) aB.map).naturality f).hom.toNatTrans.app x).fst ≫
        (B.toSchPseudofunctor.map f).toFunctor.map
          ((((smoothAtlasSourceUnitIso hB aB r).hom.as.app W).toNatTrans.app x).fst) := by
      have h1 := smoothAtlasCechQ_reindex_naturality_fst h hB aS aB k comm r f x
      have h2 := congrArg (B.toSchPseudofunctor.map f).toFunctor.map
        (smoothAtlasReindexComparisonApp_hom_fst h hB aS aB k comm r W x)
      exact congrArg₂ (· ≫ ·) h1 h2
    exact hL.trans ((smoothAtlasSourceUnitIso_naturality_fst hB aB r f x).trans hR.symm)
  · funext m
    have : ∀ (a b : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj aS.U)).obj W'),
        Subsingleton (a ⟶ b) := fun _ _ => inferInstance
    exact Subsingleton.elim _ _

/-- The canonical 2-cell comparing `smoothAtlasCechQ` across a semisimplicial face map,
built via `Pseudofunctor.StrongTrans.isoMk` from `smoothAtlasReindexComparisonApp`. -/
private def smoothAtlasReindexComparison {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) :
    smoothAtlasCechQ h hB aS aB k comm i ≫
        relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map ≅
      HodgeAtoms.Stack.ofPresheafHom ((representedSmoothCech B hB aB).map r).hom ≫
        smoothAtlasCechQ h hB aS aB k comm j :=
  Pseudofunctor.StrongTrans.isoMk
    (smoothAtlasReindexComparisonApp h hB aS aB k comm r)
    (fun {_ _} f => smoothAtlasReindexComparison_naturality h hB aS aB k comm r f)

set_option backward.isDefEq.respectTransparency false in
/-- First-factor evaluation of `smoothAtlasReindexComparison`. -/
private theorem smoothAtlasReindexComparison_app_fst {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (T : Scheme.{u}ᵒᵖ)
    (x : ((representedSmoothCech B hB aB).obj i).obj.obj T) :
    (((smoothAtlasReindexComparison h hB aS aB k comm r).hom.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk x))).fst =
    (((smoothAtlasSourceUnitIso hB aB r).hom.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk x))).fst := by
  have h1 := congrArg (·.fst) (strongTrans_isoMk_hom_app_val
    (smoothAtlasReindexComparisonApp h hB aS aB k comm r)
    (fun {_ _} f => smoothAtlasReindexComparison_naturality h hB aS aB k comm r f)
    ⟨T⟩ (ULift.up (Discrete.mk x)))
  exact h1.trans (smoothAtlasReindexComparisonApp_hom_fst h hB aS aB k comm r ⟨T⟩
    (ULift.up (Discrete.mk x)))

set_option backward.isDefEq.respectTransparency false in
/-- Post-composing with a pointwise fully faithful strong transformation `R : Z₁ ⟶ Z₂`
induces an isomorphism on the fibre-product presheaves `F ×_{Z₁} F ≅ F ×_{Z₂} F`. -/
private def twoFibrePresheafIsoOfFullyFaithful {F : SchemePresheaf.{u}}
    {Z₁ Z₂ : SchPseudofunctor.{u}}
    (q : (Pseudofunctor.ofPresheaf.{u + 1} F : SchPseudofunctor.{u}) ⟶ Z₁)
    (R : Z₁ ⟶ Z₂)
    (hFF : ∀ T : Scheme.{u}ᵒᵖ, (R.app ⟨T⟩).toFunctor.FullyFaithful) :
    schemePresheafTwoFibrePresheaf.{u} F F q q ≅
      schemePresheafTwoFibrePresheaf.{u} F F (q ≫ R) (q ≫ R) := by
  let qR : (Pseudofunctor.ofPresheaf.{u + 1} F : SchPseudofunctor.{u}) ⟶ Z₂ := q ≫ R
  let toM : schemePresheafTwoFibrePresheaf.{u} F F q q ⟶
      schemePresheafTwoFibrePresheaf.{u} F F qR qR :=
    { app T := TypeCat.ofHom fun p =>
        { fst := p.fst
          snd := p.snd
          iso := (R.app ⟨T⟩).toFunctor.mapIso p.iso }
      naturality {T T'} f := by
        ext p
        let c₁ : CategoricalPullback (qR.app ⟨T'⟩).toFunctor (qR.app ⟨T'⟩).toFunctor :=
          ⟨ULift.up (Discrete.mk (F.map f p.fst.as)),
            ULift.up (Discrete.mk (F.map f p.snd.as)),
            (R.app ⟨T'⟩).toFunctor.mapIso
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} q q).map f.toLoc).toFunctor.obj
                ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩).iso⟩
        let c₂ : CategoricalPullback (qR.app ⟨T'⟩).toFunctor (qR.app ⟨T'⟩).toFunctor :=
          ⟨ULift.up (Discrete.mk (F.map f p.fst.as)),
            ULift.up (Discrete.mk (F.map f p.snd.as)),
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} qR qR).map f.toLoc).toFunctor.obj
              ⟨ULift.up p.fst, ULift.up p.snd, (R.app ⟨T⟩).toFunctor.mapIso p.iso⟩).iso⟩
        have hhom : c₁ ⟶ c₂ :=
          { fst := 𝟙 _
            snd := 𝟙 _
            w := by
              have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} q q f
                ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
              have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} qR qR f
                ⟨ULift.up p.fst, ULift.up p.snd, (R.app ⟨T⟩).toFunctor.mapIso p.iso⟩
              have hRnat := ((R.naturality f.toLoc).hom.toNatTrans).naturality p.iso.hom
              have hRinv : (R.naturality f.toLoc).hom.toNatTrans.app
                    ((q.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)) ≫
                  (R.naturality f.toLoc).inv.toNatTrans.app
                    ((q.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)) = 𝟙 _ :=
                congrArg (fun m => m.toNatTrans.app ((q.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)))
                  (R.naturality f.toLoc).hom_inv_id
              change (qR.app ⟨T'⟩).toFunctor.map (𝟙 _) ≫ c₂.iso.hom =
                c₁.iso.hom ≫ (qR.app ⟨T'⟩).toFunctor.map (𝟙 _)
              simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
              dsimp only [c₁, c₂, Functor.mapIso_hom]
              rw [h1, h2]
              simp only [qR, Pseudofunctor.StrongTrans.comp_naturality_hom_app,
                Pseudofunctor.StrongTrans.comp_naturality_inv_app,
                CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp,
                Category.assoc]
              have hRnat' : (R.naturality f.toLoc).hom.toNatTrans.app
                    ((q.app ⟨T⟩).toFunctor.obj (ULift.up p.fst)) ≫
                  (Z₂.map f.toLoc).toFunctor.map ((R.app ⟨T⟩).toFunctor.map p.iso.hom) =
                (R.app ⟨T'⟩).toFunctor.map ((Z₁.map f.toLoc).toFunctor.map p.iso.hom) ≫
                  (R.naturality f.toLoc).hom.toNatTrans.app
                    ((q.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)) := hRnat.symm
              rw [← Category.assoc ((R.naturality f.toLoc).hom.toNatTrans.app _), hRnat']
              simp only [Category.assoc]
              rw [← Category.assoc ((R.naturality f.toLoc).hom.toNatTrans.app _), hRinv,
                Category.id_comp] }
        have heq := categoricalPullbackULift_eq_of_hom hhom
        exact congrArg (fun c : CategoricalPullback (qR.app ⟨T'⟩).toFunctor (qR.app ⟨T'⟩).toFunctor =>
          (⟨c.fst.down, c.snd.down, c.iso⟩ :
            CategoricalPullback
              (CategoryTheory.ULift.upFunctor ⋙ (qR.app ⟨T'⟩).toFunctor)
              (CategoryTheory.ULift.upFunctor ⋙ (qR.app ⟨T'⟩).toFunctor))) heq }
  have hIsoApp : ∀ T : Scheme.{u}ᵒᵖ, IsIso (toM.app T) := fun T => by
    let invT : (schemePresheafTwoFibrePresheaf.{u} F F qR qR).obj T ⟶
        (schemePresheafTwoFibrePresheaf.{u} F F q q).obj T :=
      TypeCat.ofHom fun p =>
        { fst := p.fst
          snd := p.snd
          iso := (hFF T).preimageIso p.iso }
    refine ⟨⟨invT, ?_, ?_⟩⟩
    · apply ConcreteCategory.hom_ext
      intro p
      cases p with | mk fst snd iso =>
      change (⟨fst, snd, (hFF T).preimageIso ((R.app ⟨T⟩).toFunctor.mapIso iso)⟩ :
          (schemePresheafTwoFibrePresheaf.{u} F F q q).obj T) = ⟨fst, snd, iso⟩
      congr 1
      apply Iso.ext
      exact (hFF T).preimage_map iso.hom
    · apply ConcreteCategory.hom_ext
      intro p
      cases p with | mk fst snd iso =>
      change (⟨fst, snd, (R.app ⟨T⟩).toFunctor.mapIso ((hFF T).preimageIso iso)⟩ :
          (schemePresheafTwoFibrePresheaf.{u} F F qR qR).obj T) = ⟨fst, snd, iso⟩
      congr 1
      apply Iso.ext
      exact (hFF T).map_preimage iso.hom
  have : IsIso toM := NatIso.isIso_of_isIso_app toM
  exact asIso toM

set_option backward.isDefEq.respectTransparency false in
/-- Each degreewise fibre-product presheaf `U_n ×_{B ×_S V_n} U_n` is an algebraic space. -/
private theorem smoothAtlasW_isAlgebraicSpace {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (n : SemiSimplexCategoryᵒᵖ) :
    IsAlgebraicSpace (schemePresheafTwoFibrePresheaf
      ((representedSmoothCech B hB aB).obj n).obj
      ((representedSmoothCech B hB aB).obj n).obj
      (smoothAtlasCechQ h hB aS aB k comm n)
      (smoothAtlasCechQ h hB aS aB k comm n)) := by
  let I := Fin (n.unop.len + 1)
  let A : AlgSpace.{u} := (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) aS n).1.1
  let eA : relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 S.toSchPseudofunctor) aS.map ≌
      (ofAlgSpace A).toSchPseudofunctor :=
    (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) aS n).1.2
  let fstS : relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 S.toSchPseudofunctor) aS.map ⟶
      S.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
      (relativeCechPowerHom I aS.map)
  let fstZ : relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map ⟶ B.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
      (relativeCechPowerHom I aS.map)
  let toTarget : relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map ⟶
      relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 S.toSchPseudofunctor) aS.map :=
    relativeCechLevelMap.{u + 1, u, u, u + 1} I h aS.map
  let πA : StackInGroupoids.Hom (ofAlgSpace A) S := eA.inv ≫ fstS
  let Y : StackInGroupoids.{u} := twoFibreProductStack h πA
  let hY : IsAlgebraicStack Y :=
    twoFibreProduct_isAlgebraicStack h πA hB hS (algebraicSpace_isArtinStack A)
  let e₁ : fstZ ≫ h ≅ toTarget ≫ fstS :=
    Pseudofunctor.StrongTrans.isoMk
      (fun W => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
      (fun {W W'} f => by
        ext z
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app, Cat.Hom.isoMk_hom,
          NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, Iso.refl_hom]
        change 𝟙 _ ≫ ((h.naturality f).hom.toNatTrans.app z.fst ≫ 𝟙 _) =
          ((h.app W').toFunctor.map (𝟙 _) ≫ (h.naturality f).hom.toNatTrans.app z.fst) ≫
            (S.toSchPseudofunctor.map f).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id, Category.id_comp]
        exact (Category.comp_id ((h.naturality f).hom.toNatTrans.app z.fst)).symm)
  let e₂ : toTarget ≫ fstS ≅ (toTarget ≫ eA.hom) ≫ πA :=
    (Bicategory.whiskerLeftIso toTarget
      ((Bicategory.leftUnitor fstS).symm ≪≫
        Bicategory.whiskerRightIso eA.unit fstS ≪≫
        Bicategory.associator eA.hom eA.inv fstS)) ≪≫
      (Bicategory.associator toTarget eA.hom πA).symm
  let eComp : fstZ ≫ h ≅ (toTarget ≫ eA.hom) ≫ πA := e₁ ≪≫ e₂
  let toY : relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map ⟶ Y.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h πA fstZ (toTarget ≫ eA.hom) eComp
  have heCompVal : ∀ (T : Scheme.{u}ᵒᵖ)
      (z : (relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map).obj ⟨T⟩),
      (eComp.hom.as.app ⟨T⟩).toNatTrans.app z =
        ((eA.unit.hom.as.app ⟨T⟩).toNatTrans.app ((toTarget.app ⟨T⟩).toFunctor.obj z)).fst := by
    intro T z
    simp only [eComp, e₁, e₂, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app, Pseudofunctor.StrongTrans.associator_inv_as_app,
      Pseudofunctor.StrongTrans.leftUnitor_inv_as_app, Pseudofunctor.StrongTrans.isoMk_hom_as_app,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, Iso.refl_hom,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
    change 𝟙 _ ≫ ((𝟙 _ ≫
      (((eA.unit.hom.as.app ⟨T⟩).toNatTrans.app ((toTarget.app ⟨T⟩).toFunctor.obj z)).fst ≫ 𝟙 _)) ≫
      𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have hFF : ∀ T : Scheme.{u}ᵒᵖ, (toY.app ⟨T⟩).toFunctor.FullyFaithful := fun T => by
    let uT (z : (relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map).obj ⟨T⟩) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eA.unit ⟨T⟩)).app
        ((toTarget.app ⟨T⟩).toFunctor.obj z)
    have huThom : ∀ z, (uT z).hom =
        (eA.unit.hom.as.app ⟨T⟩).toNatTrans.app ((toTarget.app ⟨T⟩).toFunctor.obj z) := fun z => by
      simp only [uT, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    refine
      { preimage := fun {z₁ z₂} ψ =>
          let θ : (toTarget.app ⟨T⟩).toFunctor.obj z₁ ⟶ (toTarget.app ⟨T⟩).toFunctor.obj z₂ :=
            (uT z₁).hom ≫ (eA.inv.app ⟨T⟩).toFunctor.map ψ.snd ≫ (uT z₂).inv
          { fst := ψ.fst
            snd := θ.snd
            w := by
              have hψw := ψ.w
              change (h.app ⟨T⟩).toFunctor.map ψ.fst ≫ (eComp.hom.as.app ⟨T⟩).toNatTrans.app z₂ =
                (eComp.hom.as.app ⟨T⟩).toNatTrans.app z₁ ≫
                  ((eA.inv.app ⟨T⟩).toFunctor.map ψ.snd).fst at hψw
              rw [heCompVal T z₁, heCompVal T z₂, ← huThom z₁, ← huThom z₂] at hψw
              have hu2 : (uT z₂).hom.fst ≫ (uT z₂).inv.fst = 𝟙 _ :=
                congrArg (·.fst) (uT z₂).hom_inv_id
              have hθfst : θ.fst = (h.app ⟨T⟩).toFunctor.map ψ.fst := by
                change (uT z₁).hom.fst ≫ ((eA.inv.app ⟨T⟩).toFunctor.map ψ.snd).fst ≫
                    (uT z₂).inv.fst = (h.app ⟨T⟩).toFunctor.map ψ.fst
                rw [← Category.assoc, ← hψw, Category.assoc, hu2]
                exact Category.comp_id _
              funext i
              have hθw := congrFun θ.w i
              change θ.fst ≫ z₂.iso.hom i = z₁.iso.hom i ≫ (aS.map.app ⟨T⟩).toFunctor.map (θ.snd i) at hθw
              rw [hθfst] at hθw
              exact hθw }
        map_preimage := fun {z₁ z₂} ψ => by
          apply CategoricalPullback.hom_ext
          · rfl
          · exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) _ _
        preimage_map := fun {z₁ z₂} φ => by
          apply CategoricalPullback.hom_ext
          · rfl
          · funext i
            have : ∀ (a b : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj aS.U)).obj ⟨T⟩),
                Subsingleton (a ⟶ b) := fun _ _ => inferInstance
            exact Subsingleton.elim _ _ }
  exact IsAlgebraicSpace.of_iso
    (twoFibrePresheafIsoOfFullyFaithful (smoothAtlasCechQ h hB aS aB k comm n) toY hFF).symm
    (tripleSpace_isAlgebraicSpace hY
      ((representedSmoothCech B hB aB).obj n).obj
      ((representedSmoothCech B hB aB).obj n).property
      (smoothAtlasCechQ h hB aS aB k comm n ≫ toY)
      (smoothAtlasCechQ h hB aS aB k comm n ≫ toY))

set_option backward.isDefEq.respectTransparency false in
/-- Identity preservation for the face maps on `W_n`. -/
private theorem smoothAtlasW_map_id {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (n : SemiSimplexCategoryᵒᵖ) :
    twoFibrePresheafMap
      ((representedSmoothCech B hB aB).map (𝟙 n)).hom
      (relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap (𝟙 n)) h aS.map)
      (smoothAtlasReindexComparison h hB aS aB k comm (𝟙 n)) =
    𝟙 _ := by
  ext T p
  let U := representedSmoothCech B hB aB
  let q := smoothAtlasCechQ h hB aS aB k comm n
  let rep := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB n).1.2
  have thin := sourceCechLevel_isThin hB aB n T
  have hUid : ∀ x : (U.obj n).obj.obj T, ((U.map (𝟙 n)).hom.app T) x = x := fun x =>
    congrFun (congrArg (fun f => (f : _ → _)) (congrArg (fun g => g.hom.app T) (U.map_id n))) x
  let rfn := semiSimplexFinMap (𝟙 n)
  have hrfn : rfn = id := semiSimplexFinMap_id n
  have hRobj_id : ∀ (fn : Fin (n.unop.len + 1) → Fin (n.unop.len + 1)) (_ : fn = id)
      (z : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) h aS.map).obj ⟨T⟩),
      ((relativeCechReindex.{u + 1, u, u, u + 1} fn h aS.map).app ⟨T⟩).toFunctor.obj z = z := by
    rintro _ rfl _; rfl
  have hRmap_id : ∀ (fn : Fin (n.unop.len + 1) → Fin (n.unop.len + 1)) (hfn : fn = id)
      {z₁ z₂ : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) h aS.map).obj ⟨T⟩}
      (m : z₁ ⟶ z₂),
      ((relativeCechReindex.{u + 1, u, u, u + 1} fn h aS.map).app ⟨T⟩).toFunctor.map m ≫
        eqToHom (hRobj_id fn hfn z₂) =
      eqToHom (hRobj_id fn hfn z₁) ≫ m := by
    rintro _ rfl _ _ m
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hLobj_id : ∀ (fn : Fin (n.unop.len + 1) → Fin (n.unop.len + 1)) (_ : fn = id)
      (z : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) (𝟙 B.toSchPseudofunctor) aB.map).obj ⟨T⟩),
      ((relativeCechReindex.{u + 1, u, u, u + 1} fn (𝟙 B.toSchPseudofunctor) aB.map).app ⟨T⟩).toFunctor.obj z = z := by
    rintro _ rfl _; rfl
  let α := smoothAtlasReindexComparison h hB aS aB k comm (𝟙 n)
  let eUid (x : (U.obj n).obj.obj T) :
      ((Pseudofunctor.ofPresheaf.{u + 1} (U.obj n).obj).obj ⟨T⟩) :=
    ULift.up (Discrete.mk ((U.map (𝟙 n)).hom.app T x))
  let mUid (x : (U.obj n).obj.obj T) :
      eUid x ⟶ (ULift.up (Discrete.mk x) : (Pseudofunctor.ofPresheaf.{u + 1} (U.obj n).obj).obj ⟨T⟩) :=
    homOfEq (U.obj n).obj (T := T.unop) (M := eUid x) (N := ULift.up (Discrete.mk x)) (hUid x)
  have hαid (x : (U.obj n).obj.obj T) :
      (α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (q.app ⟨T⟩).toFunctor.map (mUid x) =
        eqToHom (hRobj_id rfn hrfn ((q.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) := by
    apply CategoricalPullback.hom_ext
    · have hsrc : (((smoothAtlasSourceUnitIso hB aB (𝟙 n)).hom.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk x))) ≫ (rep.inv.app ⟨T⟩).toFunctor.map (mUid x) =
          eqToHom (hLobj_id rfn hrfn ((rep.inv.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) :=
        @Subsingleton.elim _ (thin _ _) _ _
      have hsrc_fst := congrArg (·.fst) hsrc
      have hL_fst : ∀ (fn : Fin (n.unop.len + 1) → Fin (n.unop.len + 1)) (hfn : fn = id) z,
          (eqToHom (hLobj_id fn hfn z)).fst = 𝟙 z.fst := by rintro _ rfl _; rfl
      have hR_fst : ∀ (fn : Fin (n.unop.len + 1) → Fin (n.unop.len + 1)) (hfn : fn = id) z,
          (eqToHom (hRobj_id fn hfn z)).fst = 𝟙 z.fst := by rintro _ rfl _; rfl
      simp only [relativeCechLevel_comp_fst] at hsrc_fst ⊢
      rw [hL_fst rfn hrfn] at hsrc_fst
      rw [hR_fst rfn hrfn, smoothAtlasReindexComparison_app_fst]
      exact hsrc_fst
    · funext m
      have : ∀ (a b : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj aS.U)).obj ⟨T⟩),
          Subsingleton (a ⟶ b) := fun _ _ => inferInstance
      exact Subsingleton.elim _ _
  let c₁ : CategoricalPullback (q.app ⟨T⟩).toFunctor (q.app ⟨T⟩).toFunctor :=
    ⟨eUid p.fst.as, eUid p.snd.as,
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T⟩)).app (ULift.up p.fst)).symm ≪≫
        ((relativeCechReindex.{u + 1, u, u, u + 1} rfn h aS.map).app ⟨T⟩).toFunctor.mapIso p.iso ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T⟩)).app (ULift.up p.snd)⟩
  let c₂ : CategoricalPullback (q.app ⟨T⟩).toFunctor (q.app ⟨T⟩).toFunctor :=
    ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
  have hhom : c₁ ⟶ c₂ :=
    { fst := mUid p.fst.as
      snd := mUid p.snd.as
      w := by
        have h1 := hαid p.fst.as
        have h2 := hαid p.snd.as
        have hα1 : (α.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
            (α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) = 𝟙 _ :=
          congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst)) α.inv_hom_id
        have hRiso := hRmap_id rfn hrfn p.iso.hom
        have hαhom (y : (Pseudofunctor.ofPresheaf.{u + 1} (U.obj n).obj).obj ⟨T⟩) :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T⟩)).app y).hom =
              (α.hom.as.app ⟨T⟩).toNatTrans.app y := by
          simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        have hαinv (y : (Pseudofunctor.ofPresheaf.{u + 1} (U.obj n).obj).obj ⟨T⟩) :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T⟩)).app y).inv =
              (α.inv.as.app ⟨T⟩).toNatTrans.app y := by
          simp only [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        dsimp only [c₁, c₂, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        rw [hαinv, hαhom]
        calc
          (q.app ⟨T⟩).toFunctor.map (mUid p.fst.as) ≫ p.iso.hom
              = ((α.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
                  (α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst)) ≫
                  (q.app ⟨T⟩).toFunctor.map (mUid p.fst.as) ≫ p.iso.hom := by
            rw [hα1, Category.id_comp]
          _ = (α.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
                ((α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
                  (q.app ⟨T⟩).toFunctor.map (mUid p.fst.as)) ≫ p.iso.hom := by
            simp only [Category.assoc]
          _ = (α.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
                (eqToHom (hRobj_id rfn hrfn ((q.app ⟨T⟩).toFunctor.obj (ULift.up p.fst))) ≫ p.iso.hom) := by
            rw [h1]
          _ = (α.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up p.fst) ≫
                (((relativeCechReindex.{u + 1, u, u, u + 1} rfn h aS.map).app ⟨T⟩).toFunctor.map p.iso.hom ≫
                  eqToHom (hRobj_id rfn hrfn ((q.app ⟨T⟩).toFunctor.obj (ULift.up p.snd)))) := by
            rw [← hRiso]
          _ = _ := by
            rw [← h2]
            simp only [Category.assoc] }
  have heq := categoricalPullbackULift_eq_of_hom hhom
  exact congrArg (fun c : CategoricalPullback (q.app ⟨T⟩).toFunctor (q.app ⟨T⟩).toFunctor =>
    (⟨c.fst.down, c.snd.down, c.iso⟩ :
      CategoricalPullback
        (CategoryTheory.ULift.upFunctor ⋙ (q.app ⟨T⟩).toFunctor)
        (CategoryTheory.ULift.upFunctor ⋙ (q.app ⟨T⟩).toFunctor))) heq

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise coherence for `smoothAtlasReindexComparison` across a composite of face maps. -/
private theorem smoothAtlasW_map_comp_pt {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    {i j l : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (s : j ⟶ l)
    (T : Scheme.{u}ᵒᵖ) (x : ((representedSmoothCech B hB aB).obj i).obj.obj T) :
    ((smoothAtlasReindexComparison h hB aS aB k comm (r ≫ s)).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) ≫
      ((smoothAtlasCechQ h hB aS aB k comm l).app ⟨T⟩).toFunctor.map
        (homOfEq ((representedSmoothCech B hB aB).obj l).obj (T := T.unop)
          (M := ULift.up (Discrete.mk (((representedSmoothCech B hB aB).map (r ≫ s)).hom.app T x)))
          (N := ULift.up (Discrete.mk (((representedSmoothCech B hB aB).map s).hom.app T
            (((representedSmoothCech B hB aB).map r).hom.app T x))))
          (congrFun (congrArg (fun g => (g : _ → _)) (congrArg (fun f => f.app T)
            (representedSmoothCech_map_comp hB aB r s))) x)) =
    eqToHom (relativeCechReindex_comp_obj h aS.map (semiSimplexFinMap r) (semiSimplexFinMap s)
        (semiSimplexFinMap (r ≫ s)) (semiSimplexFinMap_comp r s) T
        (((smoothAtlasCechQ h hB aS aB k comm i).app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk x)))) ≫
      ((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap s) h aS.map).app ⟨T⟩).toFunctor.map
        (((smoothAtlasReindexComparison h hB aS aB k comm r).hom.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk x))) ≫
      ((smoothAtlasReindexComparison h hB aS aB k comm s).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk (((representedSmoothCech B hB aB).map r).hom.app T x))) := by
  have thin := sourceCechLevel_isThin hB aB l T
  let repL := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB l).1.2
  let mComp := homOfEq ((representedSmoothCech B hB aB).obj l).obj (T := T.unop)
    (M := ULift.up (Discrete.mk (((representedSmoothCech B hB aB).map (r ≫ s)).hom.app T x)))
    (N := ULift.up (Discrete.mk (((representedSmoothCech B hB aB).map s).hom.app T
      (((representedSmoothCech B hB aB).map r).hom.app T x))))
    (congrFun (congrArg (fun g => (g : _ → _)) (congrArg (fun f => f.app T)
      (representedSmoothCech_map_comp hB aB r s))) x)
  apply CategoricalPullback.hom_ext
  · let gr := ((smoothAtlasSourceUnitIso hB aB r).hom.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk x))
    let gs := ((smoothAtlasSourceUnitIso hB aB s).hom.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk (((representedSmoothCech B hB aB).map r).hom.app T x)))
    let grs := ((smoothAtlasSourceUnitIso hB aB (r ≫ s)).hom.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk x))
    let hL := relativeCechReindex_comp_obj (𝟙 B.toSchPseudofunctor) aB.map
      (semiSimplexFinMap r) (semiSimplexFinMap s) (semiSimplexFinMap (r ≫ s))
      (semiSimplexFinMap_comp r s) T
      (((relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
        (stackIdentity_isRepresentable B) aB i).1.2.inv.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk x)))
    have hsrc : grs ≫ (repL.inv.app ⟨T⟩).toFunctor.map mComp =
        eqToHom hL ≫
          ((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap s)
            (𝟙 B.toSchPseudofunctor) aB.map).app ⟨T⟩).toFunctor.map gr ≫ gs :=
      @Subsingleton.elim _ (thin _ _) _ _
    have hsrc_fst := congrArg (·.fst) hsrc
    simp only [relativeCechLevel_comp_fst] at hsrc_fst
    rw [relativeCechReindex_comp_obj_eqToHom_fst _ _ _ _ _ (semiSimplexFinMap_comp r s)] at hsrc_fst
    have hsrc_fst' := hsrc_fst.trans (Category.id_comp _)
    simp only [relativeCechLevel_comp_fst]
    rw [smoothAtlasReindexComparison_app_fst,
      relativeCechReindex_comp_obj_eqToHom_fst _ _ _ _ _ (semiSimplexFinMap_comp r s)]
    have hRs_fst : ∀ {a b} (m : a ⟶ b),
        (((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap s) h aS.map).app ⟨T⟩).toFunctor.map m).fst =
        m.fst := fun _ => rfl
    have hQL_fst : ∀ {a b} (m : a ⟶ b),
        (((smoothAtlasCechQ h hB aS aB k comm l).app ⟨T⟩).toFunctor.map m).fst =
        ((repL.inv.app ⟨T⟩).toFunctor.map m).fst := fun _ => rfl
    rw [hRs_fst, hQL_fst, smoothAtlasReindexComparison_app_fst,
      smoothAtlasReindexComparison_app_fst]
    exact hsrc_fst'.trans (Category.id_comp _).symm
  · funext m
    have : ∀ (a b : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj aS.U)).obj ⟨T⟩),
        Subsingleton (a ⟶ b) := fun _ _ => inferInstance
    exact Subsingleton.elim _ _

/-- Composition preservation for the face maps on `W_n`. -/
private theorem smoothAtlasW_map_comp {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    {i j l : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (s : j ⟶ l) :
    twoFibrePresheafMap
      ((representedSmoothCech B hB aB).map (r ≫ s)).hom
      (relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap (r ≫ s)) h aS.map)
      (smoothAtlasReindexComparison h hB aS aB k comm (r ≫ s)) =
    twoFibrePresheafMap
      ((representedSmoothCech B hB aB).map r).hom
      (relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map)
      (smoothAtlasReindexComparison h hB aS aB k comm r) ≫
    twoFibrePresheafMap
      ((representedSmoothCech B hB aB).map s).hom
      (relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap s) h aS.map)
      (smoothAtlasReindexComparison h hB aS aB k comm s) :=
  twoFibrePresheafMap_comp_eq
    ((representedSmoothCech B hB aB).map r).hom
    ((representedSmoothCech B hB aB).map s).hom
    ((representedSmoothCech B hB aB).map (r ≫ s)).hom
    (representedSmoothCech_map_comp hB aB r s)
    (relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map)
    (relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap s) h aS.map)
    (relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap (r ≫ s)) h aS.map)
    (smoothAtlasReindexComparison h hB aS aB k comm r)
    (smoothAtlasReindexComparison h hB aS aB k comm s)
    (smoothAtlasReindexComparison h hB aS aB k comm (r ≫ s))
    (relativeCechReindex_comp_obj h aS.map (semiSimplexFinMap r) (semiSimplexFinMap s)
      (semiSimplexFinMap (r ≫ s)) (semiSimplexFinMap_comp r s))
    (relativeCechReindex_comp_map h aS.map (semiSimplexFinMap r) (semiSimplexFinMap s)
      (semiSimplexFinMap (r ≫ s)) (semiSimplexFinMap_comp r s))
    (smoothAtlasW_map_comp_pt h hB aS aB k comm r s)

/-- The semisimplicial diagram of algebraic spaces `W_n = U_n ×_{B ×_S V_n} U_n`. -/
private def smoothAtlasW {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h) :
    SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u} where
  obj n := ⟨schemePresheafTwoFibrePresheaf
    ((representedSmoothCech B hB aB).obj n).obj
    ((representedSmoothCech B hB aB).obj n).obj
    (smoothAtlasCechQ h hB aS aB k comm n)
    (smoothAtlasCechQ h hB aS aB k comm n),
    smoothAtlasW_isAlgebraicSpace h hB hS aS aB k comm n⟩
  map {i j} r := ObjectProperty.homMk (twoFibrePresheafMap
    ((representedSmoothCech B hB aB).map r).hom
    (relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map)
    (smoothAtlasReindexComparison h hB aS aB k comm r))
  map_id n := by
    apply ObjectProperty.hom_ext
    exact smoothAtlasW_map_id h hB aS aB k comm n
  map_comp r s := by
    apply ObjectProperty.hom_ext
    exact smoothAtlasW_map_comp h hB aS aB k comm r s

/-- The first projection `W• → U•`. -/
private def smoothAtlasP₁ {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h) :
    smoothAtlasW h hB hS aS aB k comm ⟶ representedSmoothCech B hB aB where
  app _ := ObjectProperty.homMk
    { app := fun _ => TypeCat.ofHom fun p => p.fst.as
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The second projection `W• → U•`. -/
private def smoothAtlasP₂ {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h) :
    smoothAtlasW h hB hS aS aB k comm ⟶ representedSmoothCech B hB aB where
  app _ := ObjectProperty.homMk
    { app := fun _ => TypeCat.ofHom fun p => p.snd.as
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The diagonal section `U• → W•`. -/
private def smoothAtlasDiag {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h) :
    representedSmoothCech B hB aB ⟶ smoothAtlasW h hB hS aS aB k comm where
  app n := ObjectProperty.homMk (twoFibrePresheafDiag (smoothAtlasCechQ h hB aS aB k comm n))
  naturality i j r := by
    apply ObjectProperty.hom_ext
    exact twoFibrePresheafDiag_natural
      ((representedSmoothCech B hB aB).map r).hom
      (relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map)
      (smoothAtlasReindexComparison h hB aS aB k comm r)

set_option backward.isDefEq.respectTransparency false in
/-- Both projections agree after composing with `smoothAtlasCechMap`. -/
private theorem smoothAtlasSplitPair_ht {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h) :
    smoothAtlasP₁ h hB hS aS aB k comm ≫ smoothAtlasCechMap h hB hS aS aB k comm =
      smoothAtlasP₂ h hB hS aS aB k comm ≫ smoothAtlasCechMap h hB hS aS aB k comm := by
  ext n T p
  let I := Fin (n.unop.len + 1)
  let t := smoothAtlasCechMap h hB hS aS aB k comm
  let h' : B.toSchPseudofunctor ⟶ S.toSchPseudofunctor := h
  let idB : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor := 𝟙 B.toSchPseudofunctor
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 S.toSchPseudofunctor
  let commId : h' ≫ idS ≅ idB ≫ h' :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h').symm
  let repB := (relativeCechAlgebraicSpaceModels hB idB
    (stackIdentity_isRepresentable B) aB n).1.2
  let repS := (relativeCechAlgebraicSpaceModels hS idS
    (stackIdentity_isRepresentable S) aS n).1.2
  obtain ⟨_, hpts⟩ := relativeCechSquareSourceMap_hasPoints hS hB idS idB
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable B) h h commId aS aB k comm
  have hsrc := ((relativeCechSquareHasPoints_iff.mp hpts) n T).1
  have hsrc' := relativeCechSquareSourceHasPointsAtForStacks_iff.mp hsrc
  obtain ⟨e₁⟩ := hsrc' p.fst.as
  obtain ⟨e₂⟩ := hsrc' p.snd.as
  let bridge (z : (relativeCechLevel.{u + 1, u, u, u + 1} I idB aB.map).obj ⟨T⟩) :
      relativeCechSquarePoint.{u + 1, u, u, u + 1} commId comm I ⟨T⟩ z ≅
        ((relativeCechLevelMap.{u + 1, u, u, u + 1} I h aS.map).app ⟨T⟩).toFunctor.obj
          (((smoothAtlasLevelMap h aS aB k comm I).app ⟨T⟩).toFunctor.obj z) :=
    let ι := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commId ⟨T⟩)).app z.fst
    (eqToIso (relativeCechSquarePoint_eq commId comm I ⟨T⟩ z)) ≪≫
      CategoricalPullback.mkIso ι (Iso.refl _) (by
        funext i
        have hcinv : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨T⟩)).app (z.snd i)).inv =
            (comm.inv.as.app ⟨T⟩).toNatTrans.app (z.snd i) := by
          simp only [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        change ι.hom ≫ ((h.app ⟨T⟩).toFunctor.map (z.iso.hom i) ≫
            (comm.inv.as.app ⟨T⟩).toNatTrans.app (z.snd i)) =
          (ι.hom ≫ ((h.app ⟨T⟩).toFunctor.map (z.iso.hom i) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨T⟩)).app (z.snd i)).inv)) ≫
            (aS.map.app ⟨T⟩).toFunctor.map (𝟙 _)
        rw [hcinv, CategoryTheory.Functor.map_id]
        exact (Category.comp_id _).symm)
  let δ : (repS.inv.app ⟨T⟩).toFunctor.obj ⟨⟨(t.app n).hom.app T p.fst.as⟩⟩ ≅
      (repS.inv.app ⟨T⟩).toFunctor.obj ⟨⟨(t.app n).hom.app T p.snd.as⟩⟩ :=
    e₁ ≪≫ bridge ((repB.inv.app ⟨T⟩).toFunctor.obj ⟨p.fst⟩) ≪≫
      ((relativeCechLevelMap.{u + 1, u, u, u + 1} I h aS.map).app ⟨T⟩).toFunctor.mapIso p.iso ≪≫
      (bridge ((repB.inv.app ⟨T⟩).toFunctor.obj ⟨p.snd⟩)).symm ≪≫ e₂.symm
  let counit := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp repS.counit ⟨T⟩)
  exact hom_eq ((representedSmoothCech S hS aS).obj n).obj (T := T.unop)
    (((counit.app ⟨⟨(t.app n).hom.app T p.fst.as⟩⟩).symm ≪≫
      (repS.hom.app ⟨T⟩).toFunctor.mapIso δ ≪≫
      counit.app ⟨⟨(t.app n).hom.app T p.snd.as⟩⟩).hom)

set_option backward.isDefEq.respectTransparency false in
/-- Every fibre of `relativeCechLevel I h aS.map` is a groupoid. -/
private theorem relativeCechLevel_isGroupoidValued {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (aS : SmoothAtlas S.toSchPseudofunctor) (I : Type) :
    IsGroupoidValued (relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map) := by
  intro T
  let : IsGroupoid (B.toSchPseudofunctor.obj ⟨op T⟩) := B.isGroupoid T
  let : IsGroupoid (S.toSchPseudofunctor.obj ⟨op T⟩) := S.isGroupoid T
  have hsub : ∀ {a b : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj aS.U)).obj ⟨op T⟩},
      Subsingleton (a ⟶ b) := fun {_ _} => inferInstance
  refine ⟨fun {x y} φ => ?_⟩
  let invSnd : ∀ i : I, y.snd i ⟶ x.snd i := fun i =>
    homOfEq (yoneda.obj aS.U) (T := T) (hom_eq (yoneda.obj aS.U) (T := T) (φ.snd i)).symm
  have hSndHI : ∀ i : I, φ.snd i ≫ invSnd i = 𝟙 (x.snd i) := fun _ => @Subsingleton.elim _ hsub _ _
  have hSndIH : ∀ i : I, invSnd i ≫ φ.snd i = 𝟙 (y.snd i) := fun _ => @Subsingleton.elim _ hsub _ _
  let ψ : y ⟶ x :=
    { fst := inv φ.fst
      snd := invSnd
      w := by
        funext i
        have hw := congrFun φ.w i
        change (h.app ⟨op T⟩).toFunctor.map φ.fst ≫ y.iso.hom i =
          x.iso.hom i ≫ (aS.map.app ⟨op T⟩).toFunctor.map (φ.snd i) at hw
        have hFstIH : (h.app ⟨op T⟩).toFunctor.map (inv φ.fst) ≫
            (h.app ⟨op T⟩).toFunctor.map φ.fst = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
        have hSndHI' : (aS.map.app ⟨op T⟩).toFunctor.map (φ.snd i) ≫
            (aS.map.app ⟨op T⟩).toFunctor.map (invSnd i) = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp, hSndHI, CategoryTheory.Functor.map_id]
        change (h.app ⟨op T⟩).toFunctor.map (inv φ.fst) ≫ x.iso.hom i =
          y.iso.hom i ≫ (aS.map.app ⟨op T⟩).toFunctor.map (invSnd i)
        calc
          (h.app ⟨op T⟩).toFunctor.map (inv φ.fst) ≫ x.iso.hom i
              = (h.app ⟨op T⟩).toFunctor.map (inv φ.fst) ≫
                  (x.iso.hom i ≫ ((aS.map.app ⟨op T⟩).toFunctor.map (φ.snd i) ≫
                    (aS.map.app ⟨op T⟩).toFunctor.map (invSnd i))) := by
            rw [hSndHI']
            exact congrArg ((h.app ⟨op T⟩).toFunctor.map (inv φ.fst) ≫ ·) (Category.comp_id _).symm
          _ = (h.app ⟨op T⟩).toFunctor.map (inv φ.fst) ≫
                (((h.app ⟨op T⟩).toFunctor.map φ.fst ≫ y.iso.hom i) ≫
                  (aS.map.app ⟨op T⟩).toFunctor.map (invSnd i)) := by
            rw [← Category.assoc (x.iso.hom i), ← hw]
          _ = (((h.app ⟨op T⟩).toFunctor.map (inv φ.fst) ≫
                  (h.app ⟨op T⟩).toFunctor.map φ.fst) ≫ y.iso.hom i) ≫
                (aS.map.app ⟨op T⟩).toFunctor.map (invSnd i) := by
            simp only [Category.assoc]
          _ = y.iso.hom i ≫ (aS.map.app ⟨op T⟩).toFunctor.map (invSnd i) := by
            rw [hFstIH, Category.id_comp] }
  exact ⟨⟨ψ, by
    apply CategoricalPullback.hom_ext
    · exact IsIso.hom_inv_id φ.fst
    · funext i; exact hSndHI i, by
    apply CategoricalPullback.hom_ext
    · exact IsIso.inv_hom_id φ.fst
    · funext i; exact hSndIH i⟩⟩

/-- First projection from a self 2-fibre product presheaf. -/
private def twoFibrePresheafFst {F : SchemePresheaf.{u}} {Z : SchPseudofunctor.{u}}
    (q : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ Z) :
    schemePresheafTwoFibrePresheaf.{u} F F q q ⟶ F where
  app _ := TypeCat.ofHom fun p => p.fst.as
  naturality _ _ _ := rfl

/-- Second projection from a self 2-fibre product presheaf. -/
private def twoFibrePresheafSnd {F : SchemePresheaf.{u}} {Z : SchPseudofunctor.{u}}
    (q : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ Z) :
    schemePresheafTwoFibrePresheaf.{u} F F q q ⟶ F where
  app _ := TypeCat.ofHom fun p => p.snd.as
  naturality _ _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise component isomorphism of the canonical 2-cartesian square of a self 2-fibre
product presheaf. -/
private def twoFibrePresheafTwoCartesianCommApp {F : SchemePresheaf.{u}} {Z : SchPseudofunctor.{u}}
    (q : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ Z) (W : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (HodgeAtoms.Stack.ofPresheafHom (twoFibrePresheafFst q) ≫ q).app W ≅
      (HodgeAtoms.Stack.ofPresheafHom (twoFibrePresheafSnd q) ≫ q).app W :=
  Cat.Hom.isoMk (@IsDiscrete.natIso _ _ _ _ (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _) _ _
    (fun p => p.down.as.iso))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `twoFibrePresheafTwoCartesianCommApp`. -/
private theorem twoFibrePresheafTwoCartesianCommNat {F : SchemePresheaf.{u}}
    {Z : SchPseudofunctor.{u}} (q : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ Z)
    {W W' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : W ⟶ W') :
    ((Pseudofunctor.ofPresheaf.{u + 1} (schemePresheafTwoFibrePresheaf.{u} F F q q)).map f ◁
        (twoFibrePresheafTwoCartesianCommApp q W').hom) ≫
      ((HodgeAtoms.Stack.ofPresheafHom (twoFibrePresheafSnd q) ≫ q).naturality f).hom =
    ((HodgeAtoms.Stack.ofPresheafHom (twoFibrePresheafFst q) ≫ q).naturality f).hom ≫
      ((twoFibrePresheafTwoCartesianCommApp q W).hom ▷ Z.map f) := by
  let V := Pseudofunctor.ofPresheaf.{u + 1} (schemePresheafTwoFibrePresheaf.{u} F F q q)
  let fstM := HodgeAtoms.Stack.ofPresheafHom (twoFibrePresheafFst q)
  let sndM := HodgeAtoms.Stack.ofPresheafHom (twoFibrePresheafSnd q)
  rcases W with ⟨T⟩
  rcases W' with ⟨T'⟩
  ext p
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  have heval1 : (twoFibrePresheafTwoCartesianCommApp q ⟨T'⟩).hom.toNatTrans.app
      ((V.map f).toFunctor.obj p) = ((V.map f).toFunctor.obj p).down.as.iso.hom :=
    @IsDiscrete.natIso_hom_app _ _ _ _ (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _)
      ((fstM ≫ q).app ⟨T'⟩).toFunctor ((sndM ≫ q).app ⟨T'⟩).toFunctor
      (fun x => x.down.as.iso) ((V.map f).toFunctor.obj p)
  have heval2 : (twoFibrePresheafTwoCartesianCommApp q ⟨T⟩).hom.toNatTrans.app p =
      p.down.as.iso.hom :=
    @IsDiscrete.natIso_hom_app _ _ _ _ (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _)
      ((fstM ≫ q).app ⟨T⟩).toFunctor ((sndM ≫ q).app ⟨T⟩).toFunctor
      (fun x => x.down.as.iso) p
  have hfstN : (fstM.naturality f).hom.toNatTrans.app p = 𝟙 _ := Subsingleton.elim _ _
  have hsndN : (sndM.naturality f).hom.toNatTrans.app p = 𝟙 _ := Subsingleton.elim _ _
  have hq1 : (q.app ⟨T'⟩).toFunctor.map ((sndM.naturality f).hom.toNatTrans.app p) = 𝟙 _ := by
    rw [hsndN]; exact CategoryTheory.Functor.map_id _ _
  have hq2 : (q.app ⟨T'⟩).toFunctor.map ((fstM.naturality f).hom.toNatTrans.app p) = 𝟙 _ := by
    rw [hfstN]; exact CategoryTheory.Functor.map_id _ _
  have hiso : (twoFibrePresheafTwoCartesianCommApp q ⟨T'⟩).hom.toNatTrans.app
        ((V.map f).toFunctor.obj p) =
      (q.naturality f).hom.toNatTrans.app ((fstM.app ⟨T⟩).toFunctor.obj p) ≫
        (Z.map f).toFunctor.map p.down.as.iso.hom ≫
        (q.naturality f).inv.toNatTrans.app ((sndM.app ⟨T⟩).toFunctor.obj p) :=
    heval1.trans (twoFibreProduct_map_obj_iso_hom.{u, u + 1} q q f.as
      ⟨ULift.up p.down.as.fst, ULift.up p.down.as.snd, p.down.as.iso⟩)
  have hqinv : (q.naturality f).inv.toNatTrans.app ((sndM.app ⟨T⟩).toFunctor.obj p) ≫
      (q.naturality f).hom.toNatTrans.app ((sndM.app ⟨T⟩).toFunctor.obj p) = 𝟙 _ :=
    congrArg (fun m => m.toNatTrans.app ((sndM.app ⟨T⟩).toFunctor.obj p)) (q.naturality f).inv_hom_id
  have h1 : (q.app ⟨T'⟩).toFunctor.map ((sndM.naturality f).hom.toNatTrans.app p) ≫
      (q.naturality f).hom.toNatTrans.app ((sndM.app ⟨T⟩).toFunctor.obj p) =
    (q.naturality f).hom.toNatTrans.app ((sndM.app ⟨T⟩).toFunctor.obj p) := by
    rw [hq1]; exact Category.id_comp _
  have h2 : (q.app ⟨T'⟩).toFunctor.map ((fstM.naturality f).hom.toNatTrans.app p) ≫
      (q.naturality f).hom.toNatTrans.app ((fstM.app ⟨T⟩).toFunctor.obj p) =
    (q.naturality f).hom.toNatTrans.app ((fstM.app ⟨T⟩).toFunctor.obj p) := by
    rw [hq2]; exact Category.id_comp _
  change ((twoFibrePresheafTwoCartesianCommApp q ⟨T'⟩).hom.toNatTrans.app
        ((V.map f).toFunctor.obj p)) ≫
      ((q.app ⟨T'⟩).toFunctor.map ((sndM.naturality f).hom.toNatTrans.app p) ≫
        (q.naturality f).hom.toNatTrans.app ((sndM.app ⟨T⟩).toFunctor.obj p)) =
    ((q.app ⟨T'⟩).toFunctor.map ((fstM.naturality f).hom.toNatTrans.app p) ≫
        (q.naturality f).hom.toNatTrans.app ((fstM.app ⟨T⟩).toFunctor.obj p)) ≫
      (Z.map f).toFunctor.map ((twoFibrePresheafTwoCartesianCommApp q ⟨T⟩).hom.toNatTrans.app p)
  rw [h1, h2, hiso, heval2]
  simp only [Category.assoc, hqinv]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical 2-cartesian square exhibiting `schemePresheafTwoFibrePresheaf F F q q` as
the 2-fibre product of `ofPresheaf F` with itself over `Z`. -/
private def twoFibrePresheafTwoCartesianSquare {F : SchemePresheaf.{u}}
    {Z : SchPseudofunctor.{u}} (hZ : IsGroupoidValued Z)
    (q : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ Z) :
    TwoCartesianSquare q q :=
  let V := Pseudofunctor.ofPresheaf.{u + 1} (schemePresheafTwoFibrePresheaf.{u} F F q q)
  let fstM := HodgeAtoms.Stack.ofPresheafHom (twoFibrePresheafFst q)
  let sndM := HodgeAtoms.Stack.ofPresheafHom (twoFibrePresheafSnd q)
  let commM : fstM ≫ q ≅ sndM ≫ q :=
    Pseudofunctor.StrongTrans.isoMk
      (twoFibrePresheafTwoCartesianCommApp q)
      (fun {_ _} f => twoFibrePresheafTwoCartesianCommNat q f)
  have hFgrp : IsGroupoidValued (Pseudofunctor.ofPresheaf.{u + 1} F) := fun T =>
    { all_isIso := fun {x y} f => by
        rcases x with ⟨⟨x⟩⟩
        rcases y with ⟨⟨y⟩⟩
        have hx : x = y := hom_eq F (T := T) f
        subst hx
        exact ⟨⟨𝟙 _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩ }
  { isGroupoidValued_source := hFgrp
    isGroupoidValued_target := hZ
    isGroupoidValued_base := hFgrp
    apex := V
    fst := fstM
    snd := sndM
    comm := commM
    isEquivalence := fun b => by
      let G := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (q.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor (V.obj ⟨b⟩)).obj
        ({ fst := (fstM.app ⟨b⟩).toFunctor
           snd := (sndM.app ⟨b⟩).toFunctor
           iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commM ⟨b⟩) } :
          CategoricalPullback.CatCommSqOver (q.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor (V.obj ⟨b⟩))
      have hsub : ∀ {A : Type u} {x y : ULift.{u + 1} (Discrete A)} (a c : x ⟶ y), a = c :=
        fun a c => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) a c
      let invG : CategoricalPullback (q.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor ⥤ V.obj ⟨b⟩ :=
        { obj c := ULift.up (Discrete.mk
            (⟨c.fst.down, c.snd.down, c.iso⟩ : (schemePresheafTwoFibrePresheaf.{u} F F q q).obj b))
          map {c₁ c₂} m := homOfEq (schemePresheafTwoFibrePresheaf.{u} F F q q) (T := b.unop)
            (by cases categoricalPullbackULift_eq_of_hom m; rfl)
          map_id _ := hsub _ _
          map_comp _ _ := hsub _ _ }
      have hcommEval : ∀ (p : V.obj ⟨b⟩),
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commM ⟨b⟩)).app p).hom =
            p.down.as.iso.hom := fun p => by
        have h1 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commM ⟨b⟩)).app p).hom =
            (commM.hom.as.app ⟨b⟩).toNatTrans.app p := by
          simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        exact h1.trans ((strongTrans_isoMk_hom_app_val
            (twoFibrePresheafTwoCartesianCommApp q)
            (fun {_ _} f => twoFibrePresheafTwoCartesianCommNat q f) ⟨b⟩ p).trans
          (@IsDiscrete.natIso_hom_app _ _ _ _ (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _)
            ((fstM ≫ q).app ⟨b⟩).toFunctor ((sndM ≫ q).app ⟨b⟩).toFunctor
            (fun x => x.down.as.iso) p))
      change G.IsEquivalence
      refine @Functor.IsEquivalence.mk' _ _ _ _ G invG
        (IsDiscrete.natIso (fun p => eqToIso (by
          cases p with | up d => cases d with | mk x =>
            apply congrArg ULift.up
            apply congrArg Discrete.mk
            let c₁ : CategoricalPullback (q.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
              ⟨ULift.up x.fst, ULift.up x.snd, x.iso⟩
            let c₂ : CategoricalPullback (q.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
              G.obj (ULift.up (Discrete.mk x))
            have hhom : c₁ ⟶ c₂ :=
              { fst := 𝟙 _
                snd := 𝟙 _
                w := by
                  change (q.app ⟨b⟩).toFunctor.map (𝟙 _) ≫
                    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commM ⟨b⟩)).app
                      (ULift.up (Discrete.mk x))).hom = x.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map (𝟙 _)
                  rw [hcommEval, CategoryTheory.Functor.map_id, Category.id_comp,
                    CategoryTheory.Functor.map_id]
                  exact (Category.comp_id _).symm }
            exact congrArg (fun c : CategoricalPullback (q.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor =>
              (⟨c.fst.down, c.snd.down, c.iso⟩ :
                CategoricalPullback
                  (CategoryTheory.ULift.upFunctor ⋙ (q.app ⟨b⟩).toFunctor)
                  (CategoryTheory.ULift.upFunctor ⋙ (q.app ⟨b⟩).toFunctor)))
              (categoricalPullbackULift_eq_of_hom hhom))))
        (NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          change (q.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ c.iso.hom =
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commM ⟨b⟩)).app (invG.obj c)).hom ≫
              (q.app ⟨b⟩).toFunctor.map (𝟙 _)
          rw [hcommEval, CategoryTheory.Functor.map_id, Category.id_comp,
            CategoryTheory.Functor.map_id]
          exact (Category.comp_id _).symm))
          (fun _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _)) }

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal section of a self 2-fibre product presheaf satisfies the 2-cartesian diagonal
coherence equation for `twoFibrePresheafTwoCartesianSquare`. -/
private theorem twoFibrePresheafTwoCartesianSquare_diag {F : SchemePresheaf.{u}}
    {Z : SchPseudofunctor.{u}} (hZ : IsGroupoidValued Z)
    (q : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ Z) :
    let P := twoFibrePresheafTwoCartesianSquare hZ q
    let δ : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ P.apex :=
      HodgeAtoms.Stack.ofPresheafHom (twoFibrePresheafDiag q)
    ∃ (l : δ ≫ P.fst ≅ 𝟙 (Pseudofunctor.ofPresheaf.{u + 1} F))
      (r : δ ≫ P.snd ≅ 𝟙 (Pseudofunctor.ofPresheaf.{u + 1} F)),
      Bicategory.associator δ P.fst q ≪≫ Bicategory.whiskerLeftIso δ P.comm ≪≫
        (Bicategory.associator δ P.snd q).symm =
          Bicategory.whiskerRightIso l q ≪≫ (Bicategory.whiskerRightIso r q).symm := by
  intro P δ
  let U := Pseudofunctor.ofPresheaf.{u + 1} F
  let lApp (W : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (δ ≫ P.fst).app W ≅ (Pseudofunctor.StrongTrans.id U).app W :=
    Cat.Hom.isoMk (@IsDiscrete.natIso _ _ _ _ (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _) _ _
      (fun _ => Iso.refl _))
  let rApp (W : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (δ ≫ P.snd).app W ≅ (Pseudofunctor.StrongTrans.id U).app W :=
    Cat.Hom.isoMk (@IsDiscrete.natIso _ _ _ _ (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _) _ _
      (fun _ => Iso.refl _))
  let l : δ ≫ P.fst ≅ 𝟙 U :=
    Pseudofunctor.StrongTrans.isoMk lApp (fun {_ _} _ => by ext _; exact Subsingleton.elim _ _)
  let r : δ ≫ P.snd ≅ 𝟙 U :=
    Pseudofunctor.StrongTrans.isoMk rApp (fun {_ _} _ => by ext _; exact Subsingleton.elim _ _)
  refine ⟨l, r, ?_⟩
  apply Iso.ext
  ext W x
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerRightIso_inv, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app, Pseudofunctor.StrongTrans.associator_inv_as_app,
    Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
  have hcommD : (P.comm.hom.as.app W).toNatTrans.app ((δ.app W).toFunctor.obj x) = 𝟙 _ :=
    (strongTrans_isoMk_hom_app_val
        (twoFibrePresheafTwoCartesianCommApp q)
        (fun {_ _} f => twoFibrePresheafTwoCartesianCommNat q f)
        W ((δ.app W).toFunctor.obj x)).trans
      (@IsDiscrete.natIso_hom_app _ _ _ _ (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _)
        ((P.fst ≫ q).app W).toFunctor ((P.snd ≫ q).app W).toFunctor
        (fun y => y.down.as.iso) ((δ.app W).toFunctor.obj x))
  have hlx : (l.hom.as.app W).toNatTrans.app x = 𝟙 _ :=
    (strongTrans_isoMk_hom_app_val lApp _ W x).trans
      (@IsDiscrete.natIso_hom_app _ _ _ _ (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _)
        ((δ ≫ P.fst).app W).toFunctor ((Pseudofunctor.StrongTrans.id U).app W).toFunctor
        (fun _ => Iso.refl _) x)
  have hrx : (r.inv.as.app W).toNatTrans.app x = 𝟙 _ :=
    @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) _ _
  rw [hcommD, hlx, hrx]
  change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) = (q.app W).toFunctor.map (𝟙 _) ≫ (q.app W).toFunctor.map (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- At each degree, `W_n`, `p₁`, `p₂`, and `d` exhibit the relative atlas 2-fibre product
and its diagonal over `B ×_S V_n`. -/
private theorem smoothAtlasSplitPair_relativeAtlasPullback {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h) :
    ∀ n : SemiSimplexCategoryᵒᵖ,
      let I := Fin (n.unop.len + 1)
      let rep := (relativeCechAlgebraicSpaceModels hB
        (𝟙 B.toSchPseudofunctor) (stackIdentity_isRepresentable B) aB n).1.2
      let Uₙ : SchPseudofunctor.{u} := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (AlgSpace.toPresheaf.obj ((representedSmoothCech B hB aB).obj n))
      let Vₙ : SchPseudofunctor.{u} := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (AlgSpace.toPresheaf.obj ((smoothAtlasW h hB hS aS aB k comm).obj n))
      ∃ q : Uₙ ⟶ relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map,
        (∀ X (x : Uₙ.obj X),
          Nonempty ((q.app X).toFunctor.obj x ≅
            relativeCechSquarePoint.{u + 1, u, u, u + 1} (f := h) (f' := 𝟙 B.toSchPseudofunctor)
              (h := h) (h' := 𝟙 B.toSchPseudofunctor) (t := aS.map) (t' := aB.map)
              (b := HodgeAtoms.Stack.ofPresheafHom
                (yoneda.map k)) (Iso.refl _) comm I X ((rep.inv.app X).toFunctor.obj x))) ∧
        ∃ P : TwoCartesianSquare q q,
          P.apex = Vₙ ∧
          P.fst ≍ HodgeAtoms.Stack.ofPresheafHom
            ((smoothAtlasP₁ h hB hS aS aB k comm).app n).hom ∧
          P.snd ≍ HodgeAtoms.Stack.ofPresheafHom
            ((smoothAtlasP₂ h hB hS aS aB k comm).app n).hom ∧
          ∃ (δ : Uₙ ⟶ P.apex) (l : δ ≫ P.fst ≅ 𝟙 Uₙ) (r : δ ≫ P.snd ≅ 𝟙 Uₙ),
            δ ≍ HodgeAtoms.Stack.ofPresheafHom
              ((smoothAtlasDiag h hB hS aS aB k comm).app n).hom ∧
            Bicategory.associator δ P.fst q ≪≫ Bicategory.whiskerLeftIso δ P.comm ≪≫
              (Bicategory.associator δ P.snd q).symm =
                Bicategory.whiskerRightIso l q ≪≫ (Bicategory.whiskerRightIso r q).symm := by
  intro n I rep Uₙ Vₙ
  let q : Uₙ ⟶ relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map :=
    smoothAtlasCechQ h hB aS aB k comm n
  have hpt : ∀ X (x : Uₙ.obj X),
      Nonempty ((q.app X).toFunctor.obj x ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} (f := h) (f' := 𝟙 B.toSchPseudofunctor)
          (h := h) (h' := 𝟙 B.toSchPseudofunctor) (t := aS.map) (t' := aB.map)
          (b := SchemeMap k) (Iso.refl _) comm I X ((rep.inv.app X).toFunctor.obj x)) := by
    intro X x
    let z := (rep.inv.app X).toFunctor.obj x
    let iso : relativeCechSquarePoint.{u + 1, u, u, u + 1} (f := h) (f' := 𝟙 B.toSchPseudofunctor)
          (h := h) (h' := 𝟙 B.toSchPseudofunctor) (t := aS.map) (t' := aB.map)
          (b := SchemeMap k) (Iso.refl _) comm I X z ≅ (q.app X).toFunctor.obj x :=
      (eqToIso (relativeCechSquarePoint_eq (f := h) (f' := 𝟙 B.toSchPseudofunctor)
        (h := h) (h' := 𝟙 B.toSchPseudofunctor) (t := aS.map) (t' := aB.map)
        (b := SchemeMap k) (Iso.refl _) comm I X z)) ≪≫
        CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          funext i
          have hrefl : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (Iso.refl (𝟙 B.toSchPseudofunctor ≫ h)) X)).app z.fst).hom = 𝟙 _ := by
            simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
            rfl
          have hcinv : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm X)).app
              (z.snd i)).inv = (comm.inv.as.app X).toNatTrans.app (z.snd i) := by
            simp only [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
          change (h.app X).toFunctor.map (𝟙 _) ≫ ((h.app X).toFunctor.map (z.iso.hom i) ≫
              (comm.inv.as.app X).toNatTrans.app (z.snd i)) =
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (Iso.refl (𝟙 B.toSchPseudofunctor ≫ h)) X)).app z.fst).hom ≫
              ((h.app X).toFunctor.map (z.iso.hom i) ≫
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm X)).app (z.snd i)).inv)) ≫
              (aS.map.app X).toFunctor.map (𝟙 _)
          rw [hrefl, hcinv, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.id_comp]
          exact (Category.comp_id _).symm)
    exact ⟨iso.symm⟩
  let P : TwoCartesianSquare q q :=
    twoFibrePresheafTwoCartesianSquare (relativeCechLevel_isGroupoidValued h aS I) q
  obtain ⟨l, r, hcoh⟩ :=
    twoFibrePresheafTwoCartesianSquare_diag (relativeCechLevel_isGroupoidValued h aS I) q
  exact ⟨q, hpt, P, rfl, heq_of_eq rfl, heq_of_eq rfl,
    HodgeAtoms.Stack.ofPresheafHom (twoFibrePresheafDiag q), l, r, heq_of_eq rfl, hcoh⟩

/-- The relative atlas equivalence relation of `aB` over `B ×_S aS`, constructed directly
from the degreewise 2-fibre product presheaves with their two projections and diagonal. -/
def smoothAtlasSplitPair {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h) :
    SemiSimplicialSplitPair h hB hS aS aB k comm where
  W := smoothAtlasW h hB hS aS aB k comm
  p₁ := smoothAtlasP₁ h hB hS aS aB k comm
  p₂ := smoothAtlasP₂ h hB hS aS aB k comm
  d := smoothAtlasDiag h hB hS aS aB k comm
  hd₁ := rfl
  hd₂ := rfl
  ht := smoothAtlasSplitPair_ht h hB hS aS aB k comm
  relativeAtlasPullback := smoothAtlasSplitPair_relativeAtlasPullback h hB hS aS aB k comm

set_option backward.isDefEq.respectTransparency false in
/-- When the target stack `S` has thin fibre over `T`, sections of the relation `W_m` of
`smoothAtlasSplitPair` along a semisimplicial face map `φ : m ⟶ n` are uniquely determined
by their two projections to `U_m` and their image in `W_n`, and every pair of sections of
`U_m` with equal image in `V_m` and a compatible relation in `W_n` lifts to `W_m`. -/
theorem smoothAtlasSplitPair_face_section_bijective
    {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S)
    (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor)
    (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) (T : Scheme.{u}ᵒᵖ)
    (hThinS : Quiver.IsThin (S.toSchPseudofunctor.obj ⟨T⟩)) :
    let U := representedSmoothCech B hB aB
    let l := smoothAtlasCechMap h hB hS aS aB k comm
    let D := smoothAtlasSplitPair h hB hS aS aB k comm
    (∀ w₁ w₂ : (D.W.obj m).obj.obj T,
      (D.p₁.app m).hom.app T w₁ = (D.p₁.app m).hom.app T w₂ →
      (D.p₂.app m).hom.app T w₁ = (D.p₂.app m).hom.app T w₂ →
      (D.W.map φ).hom.app T w₁ = (D.W.map φ).hom.app T w₂ →
      w₁ = w₂) ∧
    (∀ (u₁ u₂ : (U.obj m).obj.obj T) (w_n : (D.W.obj n).obj.obj T),
      (D.p₁.app n).hom.app T w_n = (U.map φ).hom.app T u₁ →
      (D.p₂.app n).hom.app T w_n = (U.map φ).hom.app T u₂ →
      (l.app m).hom.app T u₁ = (l.app m).hom.app T u₂ →
      ∃ w_m : (D.W.obj m).obj.obj T,
        (D.p₁.app m).hom.app T w_m = u₁ ∧
        (D.p₂.app m).hom.app T w_m = u₂ ∧
        (D.W.map φ).hom.app T w_m = w_n) := by
  intro U l D
  let qm := smoothAtlasCechQ h hB aS aB k comm m
  let qn := smoothAtlasCechQ h hB aS aB k comm n
  let R := relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap φ) h aS.map
  let α := smoothAtlasReindexComparison h hB aS aB k comm φ
  let αT := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T⟩)
  have hSubA : ∀ {x y : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj aS.U)).obj ⟨T⟩},
      Subsingleton (x ⟶ y) := fun {_ _} => inferInstance
  constructor
  · intro w₁ w₂ h1 h2 hφ
    cases w₁ with | mk f₁ s₁ i₁ =>
    cases w₂ with | mk f₂ s₂ i₂ =>
    have hf : f₁ = f₂ := Discrete.ext h1
    have hs : s₁ = s₂ := Discrete.ext h2
    subst hf
    subst hs
    congr 1
    apply Iso.ext
    apply CategoricalPullback.hom_ext
    · have hφ' :
          ({ fst := Discrete.mk ((U.map φ).hom.app T f₁.as),
             snd := Discrete.mk ((U.map φ).hom.app T s₁.as),
             iso := (αT.app (ULift.up f₁)).symm ≪≫
               (R.app ⟨T⟩).toFunctor.mapIso i₁ ≪≫ αT.app (ULift.up s₁) } :
            CategoricalPullback
              (CategoryTheory.ULift.upFunctor ⋙ (qn.app ⟨T⟩).toFunctor)
              (CategoryTheory.ULift.upFunctor ⋙ (qn.app ⟨T⟩).toFunctor)) =
          { fst := Discrete.mk ((U.map φ).hom.app T f₁.as),
            snd := Discrete.mk ((U.map φ).hom.app T s₁.as),
            iso := (αT.app (ULift.up f₁)).symm ≪≫
              (R.app ⟨T⟩).toFunctor.mapIso i₂ ≪≫ αT.app (ULift.up s₁) } := hφ
      have mk_iso_inj : ∀ {e₁ e₂ :
            (qn.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((U.map φ).hom.app T f₁.as))) ≅
            (qn.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((U.map φ).hom.app T s₁.as)))},
          ({ fst := Discrete.mk ((U.map φ).hom.app T f₁.as),
             snd := Discrete.mk ((U.map φ).hom.app T s₁.as),
             iso := e₁ } :
            CategoricalPullback
              (CategoryTheory.ULift.upFunctor ⋙ (qn.app ⟨T⟩).toFunctor)
              (CategoryTheory.ULift.upFunctor ⋙ (qn.app ⟨T⟩).toFunctor)) =
          { fst := Discrete.mk ((U.map φ).hom.app T f₁.as),
            snd := Discrete.mk ((U.map φ).hom.app T s₁.as),
            iso := e₂ } → e₁ = e₂ := by
        intro _ _ hEq; cases hEq; rfl
      have hφ_iso_eq :
          ((αT.app (ULift.up f₁)).symm ≪≫
              (R.app ⟨T⟩).toFunctor.mapIso i₁ ≪≫ αT.app (ULift.up s₁)) =
          ((αT.app (ULift.up f₁)).symm ≪≫
              (R.app ⟨T⟩).toFunctor.mapIso i₂ ≪≫ αT.app (ULift.up s₁)) :=
        mk_iso_inj hφ'
      have hφ_iso := congrArg (fun e => e.hom.fst) hφ_iso_eq
      have hα1 : (αT.app (ULift.up f₁)).hom.fst ≫ (αT.app (ULift.up f₁)).inv.fst = 𝟙 _ :=
        congrArg (·.fst) (αT.app (ULift.up f₁)).hom_inv_id
      have hα2 : (αT.app (ULift.up s₁)).hom.fst ≫ (αT.app (ULift.up s₁)).inv.fst = 𝟙 _ :=
        congrArg (·.fst) (αT.app (ULift.up s₁)).hom_inv_id
      change (αT.app (ULift.up f₁)).inv.fst ≫ i₁.hom.fst ≫ (αT.app (ULift.up s₁)).hom.fst =
        (αT.app (ULift.up f₁)).inv.fst ≫ i₂.hom.fst ≫ (αT.app (ULift.up s₁)).hom.fst at hφ_iso
      calc
        i₁.hom.fst = ((αT.app (ULift.up f₁)).hom.fst ≫ (αT.app (ULift.up f₁)).inv.fst) ≫
            i₁.hom.fst ≫ ((αT.app (ULift.up s₁)).hom.fst ≫ (αT.app (ULift.up s₁)).inv.fst) := by
          rw [hα1, hα2]; erw [Category.id_comp, Category.comp_id]
        _ = (αT.app (ULift.up f₁)).hom.fst ≫
            ((αT.app (ULift.up f₁)).inv.fst ≫ i₁.hom.fst ≫ (αT.app (ULift.up s₁)).hom.fst) ≫
            (αT.app (ULift.up s₁)).inv.fst := by
          simp only [Category.assoc]
        _ = (αT.app (ULift.up f₁)).hom.fst ≫
            ((αT.app (ULift.up f₁)).inv.fst ≫ i₂.hom.fst ≫ (αT.app (ULift.up s₁)).hom.fst) ≫
            (αT.app (ULift.up s₁)).inv.fst := by
          rw [hφ_iso]
        _ = ((αT.app (ULift.up f₁)).hom.fst ≫ (αT.app (ULift.up f₁)).inv.fst) ≫
            i₂.hom.fst ≫ ((αT.app (ULift.up s₁)).hom.fst ≫ (αT.app (ULift.up s₁)).inv.fst) := by
          simp only [Category.assoc]
        _ = i₂.hom.fst := by
          rw [hα1, hα2]; erw [Category.id_comp, Category.comp_id]
    · funext i
      exact @Subsingleton.elim _ hSubA _ _
  · intro u₁ u₂ w_n hp₁ hp₂ hl
    cases w_n with | mk fn sn iso_n =>
    have hfn : fn = Discrete.mk ((U.map φ).hom.app T u₁) := Discrete.ext hp₁
    have hsn : sn = Discrete.mk ((U.map φ).hom.app T u₂) := Discrete.ext hp₂
    subst hfn
    subst hsn
    let I := Fin (m.unop.len + 1)
    let z₁ := (qm.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk u₁))
    let z₂ := (qm.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk u₂))
    let β := αT.app (ULift.up (Discrete.mk u₁)) ≪≫ iso_n ≪≫
      (αT.app (ULift.up (Discrete.mk u₂))).symm
    let γB : z₁.fst ≅ z₂.fst :=
      { hom := β.hom.fst
        inv := β.inv.fst
        hom_inv_id := congrArg (·.fst) β.hom_inv_id
        inv_hom_id := congrArg (·.fst) β.inv_hom_id }
    let h' : B.toSchPseudofunctor ⟶ S.toSchPseudofunctor := h
    let idB : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor := 𝟙 B.toSchPseudofunctor
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 S.toSchPseudofunctor
    let commId : h' ≫ idS ≅ idB ≫ h' :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h').symm
    let repB := (relativeCechAlgebraicSpaceModels hB idB
      (stackIdentity_isRepresentable B) aB m).1.2
    let repS := (relativeCechAlgebraicSpaceModels hS idS
      (stackIdentity_isRepresentable S) aS m).1.2
    obtain ⟨_, hpts⟩ := relativeCechSquareSourceMap_hasPoints hS hB idS idB
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable B) h h commId aS aB k comm
    have hsrc := ((relativeCechSquareHasPoints_iff.mp hpts) m T).1
    have hsrc' := relativeCechSquareSourceHasPointsAtForStacks_iff.mp hsrc
    obtain ⟨e₁⟩ := hsrc' u₁
    obtain ⟨e₂⟩ := hsrc' u₂
    let bridge (z : (relativeCechLevel.{u + 1, u, u, u + 1} I idB aB.map).obj ⟨T⟩) :
        relativeCechSquarePoint.{u + 1, u, u, u + 1} commId comm I ⟨T⟩ z ≅
          ((relativeCechLevelMap.{u + 1, u, u, u + 1} I h aS.map).app ⟨T⟩).toFunctor.obj
            (((smoothAtlasLevelMap h aS aB k comm I).app ⟨T⟩).toFunctor.obj z) :=
      let ι := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commId ⟨T⟩)).app z.fst
      (eqToIso (relativeCechSquarePoint_eq commId comm I ⟨T⟩ z)) ≪≫
        CategoricalPullback.mkIso ι (Iso.refl _) (by
          funext i
          exact @Subsingleton.elim _ (hThinS _ _) _ _)
    let b₁ := e₁ ≪≫ bridge ((repB.inv.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk u₁)))
    let b₂ := e₂ ≪≫ bridge ((repB.inv.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk u₂)))
    let hlIso : (repS.inv.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((l.app m).hom.app T u₁))) ≅
        (repS.inv.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((l.app m).hom.app T u₂))) :=
      (repS.inv.app ⟨T⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun x => ULift.up (Discrete.mk x)) hl))
    let θ := b₁.symm ≪≫ hlIso ≪≫ b₂
    let γSnd : z₁.snd ≅ z₂.snd :=
      { hom := θ.hom.snd
        inv := θ.inv.snd
        hom_inv_id := congrArg (·.snd) θ.hom_inv_id
        inv_hom_id := congrArg (·.snd) θ.inv_hom_id }
    let γ : z₁ ≅ z₂ := CategoricalPullback.mkIso γB γSnd (by
      funext i
      exact @Subsingleton.elim _ (hThinS _ _) _ _)
    let w_m : (D.W.obj m).obj.obj T :=
      { fst := Discrete.mk u₁
        snd := Discrete.mk u₂
        iso := γ }
    refine ⟨w_m, rfl, rfl, ?_⟩
    change ({ fst := Discrete.mk ((U.map φ).hom.app T u₁),
              snd := Discrete.mk ((U.map φ).hom.app T u₂),
              iso := (αT.app (ULift.up (Discrete.mk u₁))).symm ≪≫
                (R.app ⟨T⟩).toFunctor.mapIso γ ≪≫
                αT.app (ULift.up (Discrete.mk u₂)) } :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (qn.app ⟨T⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (qn.app ⟨T⟩).toFunctor)) =
      { fst := Discrete.mk ((U.map φ).hom.app T u₁),
        snd := Discrete.mk ((U.map φ).hom.app T u₂),
        iso := iso_n }
    congr 1
    apply Iso.ext
    apply CategoricalPullback.hom_ext
    · have hα1 : (αT.app (ULift.up (Discrete.mk u₁))).inv.fst ≫
          (αT.app (ULift.up (Discrete.mk u₁))).hom.fst = 𝟙 _ :=
        congrArg (·.fst) (αT.app (ULift.up (Discrete.mk u₁))).inv_hom_id
      have hα2 : (αT.app (ULift.up (Discrete.mk u₂))).inv.fst ≫
          (αT.app (ULift.up (Discrete.mk u₂))).hom.fst = 𝟙 _ :=
        congrArg (·.fst) (αT.app (ULift.up (Discrete.mk u₂))).inv_hom_id
      change (αT.app (ULift.up (Discrete.mk u₁))).inv.fst ≫
          ((αT.app (ULift.up (Discrete.mk u₁))).hom.fst ≫ iso_n.hom.fst ≫
            (αT.app (ULift.up (Discrete.mk u₂))).inv.fst) ≫
          (αT.app (ULift.up (Discrete.mk u₂))).hom.fst = iso_n.hom.fst
      calc
        (αT.app (ULift.up (Discrete.mk u₁))).inv.fst ≫
            ((αT.app (ULift.up (Discrete.mk u₁))).hom.fst ≫ iso_n.hom.fst ≫
              (αT.app (ULift.up (Discrete.mk u₂))).inv.fst) ≫
            (αT.app (ULift.up (Discrete.mk u₂))).hom.fst
            = ((αT.app (ULift.up (Discrete.mk u₁))).inv.fst ≫
                (αT.app (ULift.up (Discrete.mk u₁))).hom.fst) ≫
              iso_n.hom.fst ≫
              ((αT.app (ULift.up (Discrete.mk u₂))).inv.fst ≫
                (αT.app (ULift.up (Discrete.mk u₂))).hom.fst) := by
          simp only [Category.assoc]
        _ = iso_n.hom.fst := by
          rw [hα1, hα2]
          erw [Category.id_comp, Category.comp_id]
    · funext i
      exact @Subsingleton.elim _ hSubA _ _

end HodgeAtoms.Stack
