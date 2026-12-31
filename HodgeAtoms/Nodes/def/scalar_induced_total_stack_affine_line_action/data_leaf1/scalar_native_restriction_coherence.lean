module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_restriction_naturality
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_comp_inv_hom_base
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_composition
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_identity

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

local notation "B" T => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp
  (scalarProdPseudofunctor ((forget X).op ⋙ R) P))

set_option backward.isDefEq.respectTransparency false

@[blueprint "_private.HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_restriction_coherence.0.HodgeAtoms.Stack.nativeScalarRestriction_unit_coherence"]
private theorem nativeScalarRestriction_unit_coherence :
    ∀ (T : LocallyDiscrete Cᵒᵖ),
    (Cat.Hom.isoMk (nativeScalarRestriction L (𝟙 T.as.unop))).hom ≫
        (nativeScalarActionApp L T.as.unop).toCatHom ◁ ((totalStack P).mapId T).hom =
      ((D).mapId T).hom ▷ (nativeScalarActionApp L T.as.unop).toCatHom ≫
        (λ_ (nativeScalarActionApp L T.as.unop).toCatHom).hom ≫
        (ρ_ (nativeScalarActionApp L T.as.unop).toCatHom).inv := by
  intro T
  apply Cat.Hom₂.ext
  ext x
  have hdom : scalarActionDomainMap T.as.unop
        (((D).mapId T).hom.toNatTrans.app x) =
      totalStackMapIdHom (scalarProdPseudofunctor ((forget X).op ⋙ R) P)
        T.as.unop (scalarActionDomainObj T.as.unop x) := by
    have hksnd : (((D).mapId T).hom.toNatTrans.app x).snd =
        totalStackMapIdHom P T.as.unop x.snd := by
      rw [← Pseudofunctor.mapId'_eq_mapId,
        TauCeti.Stack.twoFiberProduct.mapId'_hom_app_snd,
        Pseudofunctor.mapId'_eq_mapId]
      rfl
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · show (((D).mapId T).hom.toNatTrans.app x).snd.base = _
      rw [hksnd]
      simp [totalStackMapIdHom, scalarActionDomainObj]
    · apply CategoryTheory.Prod.hom_ext
      · exact Subsingleton.elim _ _
      · erw [CategoryTheory.prod_comp]
        dsimp only [CategoryTheory.Prod.mkHom]
        rw [CategoryTheory.eqToHom_snd]
        show (((D).mapId T).hom.toNatTrans.app x).snd.fiber = _
        have hα : totalStackMapIdHom P T.as.unop x.snd =
            (⟨(totalStackMapIdHom (scalarProdPseudofunctor ((forget X).op ⋙ R) P)
                  T.as.unop (scalarActionDomainObj T.as.unop x)).base,
              (totalStackMapIdHom (scalarProdPseudofunctor ((forget X).op ⋙ R) P)
                  T.as.unop (scalarActionDomainObj T.as.unop x)).fiber.2⟩ :
              (totalStackMap P (𝟙 T.as.unop)).obj x.snd ⟶ x.snd) := by
          refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
          · dsimp only [totalStackMapIdHom, scalarActionDomainObj]
          · simp only [totalStackMapIdHom, pbEq, scalarActionDomainObj,
              CategoryTheory.eqToHom_refl,
              CategoryTheory.Category.comp_id]
            erw [CategoryTheory.eqToHom_snd]
        exact Pseudofunctor.CoGrothendieck.Hom.congr (hksnd.trans hα)
  have hA : (nativeScalarActionApp L T.as.unop).toCatHom.toFunctor.map
        (((D).mapId T).hom.toNatTrans.app x) =
      (Pseudofunctor.CoGrothendieck.map
          ((ι X T.as.unop).op.toPseudofunctor.whiskerLeft
            (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L))).map
        (totalStackMapIdHom (scalarProdPseudofunctor ((forget X).op ⋙ R) P)
          T.as.unop (scalarActionDomainObj T.as.unop x)) :=
    congrArg (Pseudofunctor.CoGrothendieck.map
      ((ι X T.as.unop).op.toPseudofunctor.whiskerLeft
        (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L))).map hdom
  have hApp : ∀ {T T' : C} (φ : T' ⟶ T) (y : (D).obj ⟨op T⟩),
      (nativeScalarRestrictionApp L φ y).hom =
        (totalStackMorphismRestrictionApp
          (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L) φ
          (scalarActionDomainObj T y)).hom := fun φ y => rfl
  have hB : (NatTrans.toCatHom₂ (nativeScalarRestriction L (𝟙 T.as.unop)).hom).toNatTrans.app
        x =
      (totalStackMorphismRestrictionApp
          (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L) (𝟙 T.as.unop)
        (scalarActionDomainObj T.as.unop x)).hom := hApp (𝟙 T.as.unop) x
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, Cat.Hom.isoMk_hom,
    CategoryTheory.eqToHom_refl, CategoryTheory.Category.comp_id]
  rw [hA, hB]
  have hC : ((totalStack P).mapId T).hom.toNatTrans.app
        ((nativeScalarActionApp L T.as.unop).toCatHom.toFunctor.obj x) =
      totalStackMapIdHom P T.as.unop
        ((Pseudofunctor.CoGrothendieck.map
            ((ι X T.as.unop).op.toPseudofunctor.whiskerLeft
              (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L))).obj
          (scalarActionDomainObj T.as.unop x)) := rfl
  rw [hC]
  refine Eq.trans ?_ (CategoryTheory.Category.comp_id _).symm
  exact totalStackMorphism_restriction_id_app
    (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L)
    (scalarActionDomainObj T.as.unop x)

private theorem nativeScalarRestriction_comp_base {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : (D).obj a) :
    (((Cat.Hom.isoMk (nativeScalarRestriction L (g.as.unop ≫ f.as.unop))).hom ≫
        (nativeScalarActionApp L a.as.unop).toCatHom ◁ ((totalStack P).mapComp f g).hom).toNatTrans.app x).base =
      ((((D).mapComp f g).hom ▷ (nativeScalarActionApp L c.as.unop).toCatHom ≫
          (α_ _ _ _).hom ≫ (D).map f ◁ (Cat.Hom.isoMk (nativeScalarRestriction L g.as.unop)).hom ≫
            (α_ _ _ _).inv ≫ (Cat.Hom.isoMk (nativeScalarRestriction L f.as.unop)).hom ▷
              (totalStack P).map g ≫ (α_ _ _ _).hom).toNatTrans.app x).base := by
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app]
  repeat rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
  have hR : ((Cat.Hom.isoMk (nativeScalarRestriction L (g.as.unop ≫ f.as.unop))).hom.toNatTrans.app x).base = 𝟙 _ := by
    simp only [nativeScalarRestriction, CategoryTheory.NatIso.ofComponents_hom_app,
      nativeScalarRestrictionApp, CategoryTheory.Functor.mapIso_hom,
      Pseudofunctor.CoGrothendieck.ι_map_base]
    rfl
  rw [hR, Category.id_comp]
  have hT : (((totalStack P).mapComp f g).hom.toNatTrans.app
      ((nativeScalarActionApp L a.as.unop).toCatHom.toFunctor.obj x)).base =
    (Cat.Hom.toNatIso (X.mapComp f g)).hom.app x.snd.base := by
    exact (totalStack_comparison_comp_inv_hom_base P f.as.unop g.as.unop
      ((nativeScalarActionApp L a.as.unop).obj x)).2.1
  rw [hT]
  have hD : ((nativeScalarActionApp L c.as.unop).toCatHom.toFunctor.map
      (((D).mapComp f g).hom.toNatTrans.app x)).base =
    (Cat.Hom.toNatIso (X.mapComp f g)).hom.app x.snd.base := by
    have hA : ((nativeScalarActionApp L c.as.unop).toCatHom.toFunctor.map
        (((D).mapComp f g).hom.toNatTrans.app x)).base =
      ((((D).mapComp f g).hom.toNatTrans.app x).snd).base := rfl
    rw [hA]
    have hS : ((((D).mapComp f g).hom.toNatTrans.app x).snd).base =
        (Cat.Hom.toNatIso (X.mapComp f g)).hom.app x.snd.base := by
      rw [← Pseudofunctor.mapComp'_eq_mapComp,
        TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_snd,
        Pseudofunctor.mapComp'_eq_mapComp]
      exact (totalStack_comparison_comp_inv_hom_base P f.as.unop g.as.unop x.snd).2.1
    exact hS
  rw [hD]
  have hg : ((Cat.Hom.isoMk (nativeScalarRestriction L g.as.unop)).hom.toNatTrans.app
      (((D).map f).toFunctor.obj x)).base = 𝟙 _ := by
    simp only [nativeScalarRestriction, CategoryTheory.NatIso.ofComponents_hom_app,
      nativeScalarRestrictionApp, CategoryTheory.Functor.mapIso_hom,
      Pseudofunctor.CoGrothendieck.ι_map_base]
    rfl
  have hf : ((Cat.Hom.isoMk (nativeScalarRestriction L f.as.unop)).hom.toNatTrans.app x).base = 𝟙 _ := by
    simp only [nativeScalarRestriction, CategoryTheory.NatIso.ofComponents_hom_app,
      nativeScalarRestrictionApp, CategoryTheory.Functor.mapIso_hom,
      Pseudofunctor.CoGrothendieck.ι_map_base]
    rfl
  have hfT : (((totalStack P).map g).toFunctor.map
      ((Cat.Hom.isoMk (nativeScalarRestriction L f.as.unop)).hom.toNatTrans.app x)).base = 𝟙 _ := by
    have h1 : (((totalStack P).map g).toFunctor.map
        ((Cat.Hom.isoMk (nativeScalarRestriction L f.as.unop)).hom.toNatTrans.app x)).base =
        (X.map g).toFunctor.map
          ((Cat.Hom.isoMk (nativeScalarRestriction L f.as.unop)).hom.toNatTrans.app x).base := rfl
    rw [h1, hf]
    exact CategoryTheory.Functor.map_id _ _
  have hId : ∀ {T : C} (e : (totalStack P).obj ⟨op T⟩),
      Pseudofunctor.CoGrothendieck.Hom.base (𝟙 e) = 𝟙 e.base := fun e => rfl
  rw [hg, hfT]
  simp
  simp only [hId]
  repeat erw [Category.comp_id]

private theorem nativeScalarRestriction_comp_fiber {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : (D).obj a)
    (hbase : (((Cat.Hom.isoMk (nativeScalarRestriction L (g.as.unop ≫ f.as.unop))).hom ≫
        (nativeScalarActionApp L a.as.unop).toCatHom ◁ ((totalStack P).mapComp f g).hom).toNatTrans.app x).base =
      ((((D).mapComp f g).hom ▷ (nativeScalarActionApp L c.as.unop).toCatHom ≫
          (α_ _ _ _).hom ≫ (D).map f ◁ (Cat.Hom.isoMk (nativeScalarRestriction L g.as.unop)).hom ≫
            (α_ _ _ _).inv ≫ (Cat.Hom.isoMk (nativeScalarRestriction L f.as.unop)).hom ▷
              (totalStack P).map g ≫ (α_ _ _ _).hom).toNatTrans.app x).base) :
    (((Cat.Hom.isoMk (nativeScalarRestriction L (g.as.unop ≫ f.as.unop))).hom ≫
        (nativeScalarActionApp L a.as.unop).toCatHom ◁ ((totalStack P).mapComp f g).hom).toNatTrans.app x).fiber =
      ((((D).mapComp f g).hom ▷ (nativeScalarActionApp L c.as.unop).toCatHom ≫
          (α_ _ _ _).hom ≫ (D).map f ◁ (Cat.Hom.isoMk (nativeScalarRestriction L g.as.unop)).hom ≫
            (α_ _ _ _).inv ≫ (Cat.Hom.isoMk (nativeScalarRestriction L f.as.unop)).hom ▷
              (totalStack P).map g ≫ (α_ _ _ _).hom).toNatTrans.app x).fiber ≫
        eqToHom (hbase ▸ rfl) := by
  refine Pseudofunctor.CoGrothendieck.Hom.congr ?_
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, Cat.Hom.isoMk_hom,
    eqToHom_refl, Category.id_comp]
  convert totalStackMorphism_restriction_comp_app
    (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L)
    f.as.unop g.as.unop (scalarActionDomainObj a.as.unop x) using 1
  · rfl
  · rfl
  · repeat erw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
    have hksnd : (((D).mapComp f g).hom.toNatTrans.app x).snd =
        totalStackMapCompHom P f.as.unop g.as.unop x.snd := by
      rw [← Pseudofunctor.mapComp'_eq_mapComp,
        TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_snd,
        Pseudofunctor.mapComp'_eq_mapComp]
      rfl
    have hdom : scalarActionDomainMap (unop c.as)
          (((D).mapComp f g).hom.toNatTrans.app x) =
        totalStackMapCompHom (scalarProdPseudofunctor ((forget X).op ⋙ R) P)
          f.as.unop g.as.unop (scalarActionDomainObj (unop a.as) x) := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · show (((D).mapComp f g).hom.toNatTrans.app x).snd.base = _
        rw [hksnd]
        exact (totalStack_comparison_comp_inv_hom_base P f.as.unop g.as.unop x.snd).2.1.trans
          ((totalStack_comparison_comp_inv_hom_base
            (scalarProdPseudofunctor ((forget X).op ⋙ R) P) f.as.unop g.as.unop
            (scalarActionDomainObj (unop a.as) x)).2.1).symm
      · apply CategoryTheory.Prod.hom_ext
        · exact Subsingleton.elim _ _
        · erw [CategoryTheory.prod_comp]
          dsimp only [CategoryTheory.Prod.mkHom]
          erw [CategoryTheory.eqToHom_snd]
          show (((D).mapComp f g).hom.toNatTrans.app x).snd.fiber = _
          have hα : totalStackMapCompHom P f.as.unop g.as.unop x.snd =
              (⟨(totalStackMapCompHom (scalarProdPseudofunctor ((forget X).op ⋙ R) P)
                    f.as.unop g.as.unop (scalarActionDomainObj (unop a.as) x)).base,
                (totalStackMapCompHom (scalarProdPseudofunctor ((forget X).op ⋙ R) P)
                  f.as.unop g.as.unop (scalarActionDomainObj (unop a.as) x)).fiber.2⟩ :
                (totalStackMap P (g.as.unop ≫ f.as.unop)).obj x.snd ⟶
                  (totalStackMap P g.as.unop).obj ((totalStackMap P f.as.unop).obj x.snd)) := by
            rw [totalStackMapCompHom_eq, totalStackMapCompHom_eq]
            refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
            · dsimp only [scalarActionDomainObj]
            · show pbEq (cart_comp f.as.unop g.as.unop x.snd.base) x.snd.fiber ≫
                  (pbComp ((ι X (unop c.as)).map
                      ((Cat.Hom.toNatIso (X.mapComp f.as.unop.op.toLoc g.as.unop.op.toLoc)).hom.app
                        x.snd.base))
                    (cartesianLift (F := X) ((X.map f.as.unop.op.toLoc).toFunctor.obj x.snd.base)
                        g.as.unop ≫ cartesianLift (F := X) x.snd.base f.as.unop) x.snd.fiber).hom ≫
                  (P.map (((ι X (unop c.as)).map
                      ((Cat.Hom.toNatIso (X.mapComp f.as.unop.op.toLoc g.as.unop.op.toLoc)).hom.app
                        x.snd.base)).op.toLoc)).toFunctor.map
                    (pbComp (cartesianLift (F := X)
                        ((X.map f.as.unop.op.toLoc).toFunctor.obj x.snd.base) g.as.unop)
                      (cartesianLift (F := X) x.snd.base f.as.unop) x.snd.fiber).hom =
                (pbEq (P := scalarProdPseudofunctor ((forget X).op ⋙ R) P)
                    (cart_comp f.as.unop g.as.unop (scalarActionDomainObj (unop a.as) x).base)
                    (scalarActionDomainObj (unop a.as) x).fiber ≫
                  (pbComp (P := scalarProdPseudofunctor ((forget X).op ⋙ R) P)
                    ((ι X (unop c.as)).map
                      ((Cat.Hom.toNatIso (X.mapComp f.as.unop.op.toLoc g.as.unop.op.toLoc)).hom.app
                        (scalarActionDomainObj (unop a.as) x).base))
                    (cartesianLift (F := X)
                        ((X.map f.as.unop.op.toLoc).toFunctor.obj
                          (scalarActionDomainObj (unop a.as) x).base) g.as.unop ≫
                      cartesianLift (F := X) (scalarActionDomainObj (unop a.as) x).base
                        f.as.unop) (scalarActionDomainObj (unop a.as) x).fiber).hom ≫
                  ((scalarProdPseudofunctor ((forget X).op ⋙ R) P).map
                      (((ι X (unop c.as)).map
                        ((Cat.Hom.toNatIso (X.mapComp f.as.unop.op.toLoc g.as.unop.op.toLoc)).hom.app
                          (scalarActionDomainObj (unop a.as) x).base)).op.toLoc)).toFunctor.map
                    (pbComp (P := scalarProdPseudofunctor ((forget X).op ⋙ R) P)
                      (cartesianLift (F := X)
                          ((X.map f.as.unop.op.toLoc).toFunctor.obj
                            (scalarActionDomainObj (unop a.as) x).base) g.as.unop)
                      (cartesianLift (F := X) (scalarActionDomainObj (unop a.as) x).base
                        f.as.unop) (scalarActionDomainObj (unop a.as) x).fiber).hom).2 ≫
                  eqToHom _
              trans (pbEq (P := scalarProdPseudofunctor ((forget X).op ⋙ R) P)
                    (cart_comp f.as.unop g.as.unop (scalarActionDomainObj (unop a.as) x).base)
                    (scalarActionDomainObj (unop a.as) x).fiber ≫
                  (pbComp (P := scalarProdPseudofunctor ((forget X).op ⋙ R) P)
                    ((ι X (unop c.as)).map
                      ((Cat.Hom.toNatIso (X.mapComp f.as.unop.op.toLoc g.as.unop.op.toLoc)).hom.app
                        (scalarActionDomainObj (unop a.as) x).base))
                    (cartesianLift (F := X)
                        ((X.map f.as.unop.op.toLoc).toFunctor.obj
                          (scalarActionDomainObj (unop a.as) x).base) g.as.unop ≫
                      cartesianLift (F := X) (scalarActionDomainObj (unop a.as) x).base
                        f.as.unop) (scalarActionDomainObj (unop a.as) x).fiber).hom ≫
                  ((scalarProdPseudofunctor ((forget X).op ⋙ R) P).map
                      (((ι X (unop c.as)).map
                        ((Cat.Hom.toNatIso (X.mapComp f.as.unop.op.toLoc g.as.unop.op.toLoc)).hom.app
                          (scalarActionDomainObj (unop a.as) x).base)).op.toLoc)).toFunctor.map
                    (pbComp (P := scalarProdPseudofunctor ((forget X).op ⋙ R) P)
                      (cartesianLift (F := X)
                          ((X.map f.as.unop.op.toLoc).toFunctor.obj
                            (scalarActionDomainObj (unop a.as) x).base) g.as.unop)
                      (cartesianLift (F := X) (scalarActionDomainObj (unop a.as) x).base
                        f.as.unop) (scalarActionDomainObj (unop a.as) x).fiber).hom).2
              · simp only [CategoryTheory.prod_comp, CategoryTheory.eqToHom_snd]
                congr 1
                simp only [pbEq]
                erw [CategoryTheory.eqToHom_snd]
              · rw [show eqToHom _ = 𝟙 _ from CategoryTheory.eqToHom_refl _ _,
                  CategoryTheory.Category.comp_id]
          exact Pseudofunctor.CoGrothendieck.Hom.congr (hksnd.trans hα)
    have hA : (nativeScalarActionApp L (unop c.as)).toCatHom.toFunctor.map
          (((D).mapComp f g).hom.toNatTrans.app x) =
        (Pseudofunctor.CoGrothendieck.map
            ((ι X (unop c.as)).op.toPseudofunctor.whiskerLeft
              (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L))).map
          (totalStackMapCompHom (scalarProdPseudofunctor ((forget X).op ⋙ R) P)
            f.as.unop g.as.unop (scalarActionDomainObj (unop a.as) x)) :=
      congrArg (Pseudofunctor.CoGrothendieck.map
        ((ι X (unop c.as)).op.toPseudofunctor.whiskerLeft
          (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L))).map hdom
    have hApp : ∀ {T T' : C} (φ : T' ⟶ T) (y : (D).obj ⟨op T⟩),
        (nativeScalarRestrictionApp L φ y).hom =
          (totalStackMorphismRestrictionApp
            (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L) φ
            (scalarActionDomainObj T y)).hom := fun φ y => rfl
    have hB : (NatTrans.toCatHom₂ (nativeScalarRestriction L g.as.unop).hom).toNatTrans.app
          (((D).map f).toFunctor.obj x) =
        (totalStackMorphismRestrictionApp
            (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L) g.as.unop
          ((totalStackMap (scalarProdPseudofunctor ((forget X).op ⋙ R) P) f.as.unop).obj
            (scalarActionDomainObj (unop a.as) x))).hom := hApp g.as.unop _
    have hC : ((totalStack P).map g).toFunctor.map
          ((NatTrans.toCatHom₂ (nativeScalarRestriction L f.as.unop).hom).toNatTrans.app x) =
        (totalStackMap P g.as.unop).map
          (totalStackMorphismRestrictionApp
            (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L) f.as.unop
            (scalarActionDomainObj (unop a.as) x)).hom :=
      congrArg _ (hApp f.as.unop x)
    rw [hA, hB, hC]

@[blueprint "_private.HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_restriction_coherence.0.HodgeAtoms.Stack.nativeScalarRestriction_comp_coherence"]
private theorem nativeScalarRestriction_comp_coherence :
    ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c),
    (Cat.Hom.isoMk (nativeScalarRestriction L (g.as.unop ≫ f.as.unop))).hom ≫
        (nativeScalarActionApp L a.as.unop).toCatHom ◁ ((totalStack P).mapComp f g).hom =
      ((D).mapComp f g).hom ▷ (nativeScalarActionApp L c.as.unop).toCatHom ≫
        (α_ _ _ _).hom ≫ (D).map f ◁ (Cat.Hom.isoMk (nativeScalarRestriction L g.as.unop)).hom ≫
        (α_ _ _ _).inv ≫ (Cat.Hom.isoMk (nativeScalarRestriction L f.as.unop)).hom ▷
          (totalStack P).map g ≫ (α_ _ _ _).hom := by
  intro a b c f g
  apply Cat.Hom₂.ext
  ext x
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
  · exact nativeScalarRestriction_comp_base L f g x
  · exact nativeScalarRestriction_comp_fiber L f g x (nativeScalarRestriction_comp_base L f g x)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_native_restriction_coherence"]
theorem nativeScalarRestriction_coherence :
    (∀ (T : LocallyDiscrete Cᵒᵖ),
    (Cat.Hom.isoMk (nativeScalarRestriction L (𝟙 T.as.unop))).hom ≫
        (nativeScalarActionApp L T.as.unop).toCatHom ◁ ((totalStack P).mapId T).hom =
      ((D).mapId T).hom ▷ (nativeScalarActionApp L T.as.unop).toCatHom ≫
        (λ_ (nativeScalarActionApp L T.as.unop).toCatHom).hom ≫
        (ρ_ (nativeScalarActionApp L T.as.unop).toCatHom).inv) ∧
    (∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c),
    (Cat.Hom.isoMk (nativeScalarRestriction L (g.as.unop ≫ f.as.unop))).hom ≫
        (nativeScalarActionApp L a.as.unop).toCatHom ◁ ((totalStack P).mapComp f g).hom =
      ((D).mapComp f g).hom ▷ (nativeScalarActionApp L c.as.unop).toCatHom ≫
        (α_ _ _ _).hom ≫ (D).map f ◁ (Cat.Hom.isoMk (nativeScalarRestriction L g.as.unop)).hom ≫
        (α_ _ _ _).inv ≫ (Cat.Hom.isoMk (nativeScalarRestriction L f.as.unop)).hom ▷
          (totalStack P).map g ≫ (α_ _ _ _).hom) := by
  constructor
  · exact nativeScalarRestriction_unit_coherence L
  · exact nativeScalarRestriction_comp_coherence L


end HodgeAtoms.Stack
