module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.snd_comparison_functor
import all HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.snd_comparison_functor
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u c d

/-- The comparison functor keeps the outer `K` coordinate. -/
theorem twoFibreProductSndComparisonFunctor_obj_snd
    {C : Type c} [Category.{d} C]
    {X S H K : Pseudofunctor.{d, u + 1, d, u + 1, c, u + 2}
      (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (f : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} X S)
    (g : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} H S)
    (t : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} K H)
    (b : Cᵒᵖ)
    (x : CategoricalPullback (f.app ⟨b⟩).toFunctor
      ((Pseudofunctor.StrongTrans.vcomp t g).app ⟨b⟩).toFunctor) :
    ((twoFibreProductSndComparisonFunctor f g t b).obj x).snd = x.snd := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison functor is an equivalence of categories (pasting of pullbacks). -/
instance twoFibreProductSndComparisonFunctor_isEquivalence
    {C : Type c} [Category.{d} C]
    {X S H K : Pseudofunctor.{d, u + 1, d, u + 1, c, u + 2}
      (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (f : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} X S)
    (g : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} H S)
    (t : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} K H)
    (b : Cᵒᵖ) : (twoFibreProductSndComparisonFunctor f g t b).IsEquivalence := by
  have hfaith : (twoFibreProductSndComparisonFunctor f g t b).Faithful :=
    ⟨fun {x y} k l hkl ↦ by
      apply CategoricalPullback.hom_ext
      · exact congrArg (fun m ↦ m.fst.fst) hkl
      · exact congrArg (fun m ↦ m.snd) hkl⟩
  have hfull : (twoFibreProductSndComparisonFunctor f g t b).Full :=
    ⟨fun {x y} m ↦ by
      have hm : m.fst.snd = (t.app ⟨b⟩).toFunctor.map m.snd := by
        have mw := m.w
        change m.fst.snd ≫ 𝟙 _ = 𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map m.snd at mw
        exact (Category.comp_id _).symm.trans (mw.trans (Category.id_comp _))
      refine ⟨⟨m.fst.fst, m.snd, ?_⟩, ?_⟩
      · have hw := m.fst.w
        rw [hm] at hw
        exact hw
      · apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · rfl
          · exact hm.symm
        · rfl⟩
  have hess : (twoFibreProductSndComparisonFunctor f g t b).EssSurj :=
    ⟨fun z ↦ by
      let x : CategoricalPullback (f.app ⟨b⟩).toFunctor
          ((t.vcomp g).app ⟨b⟩).toFunctor :=
        { fst := z.fst.fst
          snd := z.snd
          iso := z.fst.iso ≪≫ (g.app ⟨b⟩).toFunctor.mapIso z.iso }
      let i₁ : ((twoFibreProductSndComparisonFunctor f g t b).obj x).fst ≅ z.fst :=
        CategoricalPullback.mkIso (Iso.refl _) z.iso.symm (by
          show (f.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ z.fst.iso.hom =
            (z.fst.iso.hom ≫ (g.app ⟨b⟩).toFunctor.map z.iso.hom) ≫
              (g.app ⟨b⟩).toFunctor.map z.iso.inv
          rw [CategoryTheory.Functor.map_id, Category.id_comp]
          exact ((Category.assoc _ _ _).trans
            ((congrArg _ (by
              rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                CategoryTheory.Functor.map_id] :
                (g.app ⟨b⟩).toFunctor.map z.iso.hom ≫
                  (g.app ⟨b⟩).toFunctor.map z.iso.inv = 𝟙 _)).trans
                (Category.comp_id _))).symm)
      refine ⟨x, ⟨CategoricalPullback.mkIso i₁ (Iso.refl z.snd) ?_⟩⟩
      change z.iso.inv ≫ z.iso.hom =
        𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 z.snd)
      simp only [Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]⟩
  haveI := hfaith
  haveI := hfull
  haveI := hess
  exact {}

set_option backward.isDefEq.respectTransparency false in
/-- The comparison functors commute with restriction along morphisms in the base category.
The comparison isomorphism uses identities on the `X` and outer `K` coordinates, and the
naturality isomorphism of `t` on the `H` coordinate. -/
def twoFibreProductSndComparisonFunctor_naturality
    {C : Type c} [Category.{d} C]
    {X S H K : Pseudofunctor.{d, u + 1, d, u + 1, c, u + 2}
      (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (f : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} X S)
    (g : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} H S)
    (t : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} K H)
    {b b' : Cᵒᵖ} (u : b ⟶ b') :
    ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (Pseudofunctor.StrongTrans.vcomp t g)).map u.toLoc).toFunctor ⋙
        twoFibreProductSndComparisonFunctor f g t b' ≅
      twoFibreProductSndComparisonFunctor f g t b ⋙
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) t).map u.toLoc).toFunctor := by
  let Z := TauCeti.Stack.twoFiberProduct.{u + 1, u} f g
  let πH := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  let F (b : Cᵒᵖ) := twoFibreProductSndComparisonFunctor f g t b
  let tg : Pseudofunctor.StrongTrans.{d, u + 1, d, u + 1, c, u + 2} K S :=
    Pseudofunctor.StrongTrans.vcomp t g
  refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (CategoricalPullback.mkIso
      (Iso.refl _)
      ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app x.snd)
      (by
        have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f g u ((F b).obj x).fst
        have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f tg u x
        have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app
          t g u.toLoc x.snd
        have hstep :
            (g.app ⟨b'⟩).toFunctor.map
                ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                (g.naturality u.toLoc).hom.toNatTrans.app
                  ((t.app ⟨b⟩).toFunctor.obj x.snd) =
              (tg.naturality u.toLoc).hom.toNatTrans.app x.snd := by
          exact hcomp.symm
        have hcompInv := Cat.Hom.inv_hom_id_toNatTrans_app
          (tg.naturality u.toLoc) x.snd
        have hgnatInv := Cat.Hom.inv_hom_id_toNatTrans_app
          (g.naturality u.toLoc) ((t.app ⟨b⟩).toFunctor.obj x.snd)
        have hinv :
            (g.naturality u.toLoc).inv.toNatTrans.app
                ((t.app ⟨b⟩).toFunctor.obj x.snd) =
              (tg.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
                (g.app ⟨b'⟩).toFunctor.map
                  ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) := by
          refine (cancel_mono ((g.naturality u.toLoc).hom.toNatTrans.app
            ((t.app ⟨b⟩).toFunctor.obj x.snd))).1 ?_
          exact hgnatInv.trans (hcompInv.symm.trans
            ((congrArg _ hstep.symm).trans (Category.assoc _ _ _).symm))
        dsimp only [Functor.comp_obj, F, πH, Z]
        change (f.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f g).map u.toLoc).toFunctor.obj ((F b).obj x).fst).iso.hom =
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f tg).map u.toLoc).toFunctor.obj x).iso.hom ≫
            (g.app ⟨b'⟩).toFunctor.map
              ((t.naturality u.toLoc).hom.toNatTrans.app x.snd)
        rw [(f.app ⟨b'⟩).toFunctor.map_id, Category.id_comp, h1, h2]
        dsimp only [F, twoFibreProductSndComparisonFunctor]
        rw [hinv]
        simp only [Category.assoc]))
    (Iso.refl _)
    (by
      have h3 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} πH t u ((F b).obj x)
      dsimp only [Functor.comp_obj, F, Iso.refl_hom, Cat.Hom.toNatIso]
      rw [h3]
      dsimp only [πH, Z]
      dsimp only [TauCeti.Stack.twoFiberProduct.snd]
      dsimp only [CategoricalPullback.π₂, CategoricalPullback.mkIso,
        Cat.Hom.isoMk_hom, NatIso.ofComponents_hom_app, Iso.refl_hom]
      simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
        NatIso.ofComponents_hom_app, Iso.refl_hom,
        Functor.toCatHom_toFunctor]
      dsimp only [F, Iso.refl_hom]
      change (t.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
          𝟙 _ ≫ (H.map u.toLoc).toFunctor.map (𝟙 _) ≫
          (t.naturality u.toLoc).inv.toNatTrans.app x.snd =
        𝟙 _ ≫ (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
      rw [(H.map u.toLoc).toFunctor.map_id,
        (t.app ⟨b'⟩).toFunctor.map_id]
      simp [Cat.Hom.comp_toFunctor, Functor.comp_obj])) ?_
  intro x y k
  apply CategoricalPullback.hom_ext
  · apply CategoricalPullback.hom_ext
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (t.naturality u.toLoc).hom.toNatTrans.naturality k.snd
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end HodgeAtoms.Stack
