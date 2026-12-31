module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_projection_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The pasting strong transformation `X x_Y U ⟶ X x_Z T` of 2-fibre products,
induced by the projection `U ⟶ Y` and the atlas `q : U ⟶ Y x_Z T`. Ported from
`twoFibreProduct_iterated_etale_atlas`
(def/chow/stack_rational_flat_pullback_comp/two_fibre_product_pullback_etale_surj),
generalised from stacks in groupoids to arbitrary pseudofunctors on schemes
(row rl2-rc-e70). -/
@[blueprint "dmStacks_twoFiberProductPastingMap"]
private noncomputable def twoFiberProductPastingMap {X Y Z : SchPseudofunctor.{u}}
    (f : X.StrongTrans Y) (g : Y.StrongTrans Z) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z)
    {U : Scheme.{u}}
    (q : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g t)) :
    (TauCeti.Stack.twoFiberProduct.{u + 1, u} f
      (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t))).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Pseudofunctor.StrongTrans.vcomp f g) t) :=
  let qY : (schemeStack U).toSchPseudofunctor.StrongTrans Y :=
    q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t)
  let pbApp (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY).obj b ⟶ (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f.vcomp g) t).obj b :=
    Cat.Hom.ofFunctor
      { obj := fun x =>
          ⟨x.fst, ((q.app b).toFunctor.obj x.snd).snd,
            (g.app b).toFunctor.mapIso x.iso ≪≫ ((q.app b).toFunctor.obj x.snd).iso⟩
        map := fun {x₁ x₂} k =>
          ⟨k.fst, ((q.app b).toFunctor.map k.snd).snd, by
            change (g.app b).toFunctor.map ((f.app b).toFunctor.map k.fst) ≫
                ((g.app b).toFunctor.map x₂.iso.hom ≫ ((q.app b).toFunctor.obj x₂.snd).iso.hom) =
              ((g.app b).toFunctor.map x₁.iso.hom ≫ ((q.app b).toFunctor.obj x₁.snd).iso.hom) ≫
                (t.app b).toFunctor.map ((q.app b).toFunctor.map k.snd).snd
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, k.w,
              CategoryTheory.Functor.map_comp, Category.assoc]
            erw [((q.app b).toFunctor.map k.snd).w, ← Category.assoc]⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext
          · rfl
          · exact congrArg (fun m => m.snd) ((q.app b).toFunctor.map_id x.snd)
        map_comp := fun k₁ k₂ => by
          apply CategoricalPullback.hom_ext
          · rfl
          · exact congrArg (fun m => m.snd) ((q.app b).toFunctor.map_comp k₁.snd k₂.snd) }
  let pbNat {a₀ b₀ : LocallyDiscrete Scheme.{u}ᵒᵖ} (w : a₀ ⟶ b₀) :
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY).map w ≫ pbApp b₀ ≅ pbApp a₀ ≫ (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f.vcomp g) t).map w :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso
        (Iso.refl _)
        ((CategoricalPullback.π₂ (g.app b₀).toFunctor (t.app b₀).toFunctor).mapIso
          ((Cat.Hom.toNatIso (q.naturality w)).app x.snd))
        (by
          have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app f g w x.fst
          have hw := ((q.naturality w).hom.toNatTrans.app x.snd).w
          have hqY_hom : (qY.naturality w).hom.toNatTrans.app x.snd =
              ((q.naturality w).hom.toNatTrans.app x.snd).fst :=
            (Pseudofunctor.StrongTrans.comp_naturality_hom_app q
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t) w x.snd).trans (Category.comp_id _)
          have hnat := (Cat.Hom.toNatIso (g.naturality w)).hom.naturality x.iso.hom
          dsimp only [Iso.refl_hom, CategoryTheory.Functor.comp_obj, pbApp]
          erw [CategoryTheory.Functor.map_id, Category.id_comp,
            twoFibreProduct_map_obj_iso_hom.{u, u + 1}, hc]
          simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc]
          erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}, ← hw, twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
          dsimp at hnat ⊢
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
          erw [← hqY_hom, ← CategoryTheory.Functor.map_comp_assoc (g.app b₀).toFunctor
              ((qY.naturality w).inv.toNatTrans.app x.snd),
            Cat.Hom.inv_hom_id_toNatTrans_app, CategoryTheory.Functor.map_id, Category.id_comp]
          erw [← Category.assoc ((g.app b₀).toFunctor.map
              ((Y.map w).toFunctor.map x.iso.hom)),
            hnat, Category.assoc]
          rfl))
      (fun {x₁ x₂} k => by
        apply CategoricalPullback.hom_ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact congrArg (fun m => m.snd)
            ((Cat.Hom.toNatIso (q.naturality w)).hom.naturality k.snd)))
  let pbMap : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY).StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f.vcomp g) t) :=
    { app := pbApp
      naturality := @pbNat
      naturality_naturality := fun {a₀ b₀ w₁ w₂} η => by
        obtain rfl : w₁ = w₂ := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
        apply CategoricalPullback.hom_ext <;> simp
      naturality_id := fun a₀ => by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
        let px : CategoricalPullback ((f.vcomp g).app a₀).toFunctor (t.app a₀).toFunctor :=
          ⟨x.fst, ((q.app a₀).toFunctor.obj x.snd).snd,
            (g.app a₀).toFunctor.mapIso x.iso ≪≫ ((q.app a₀).toFunctor.obj x.snd).iso⟩
        apply CategoricalPullback.hom_ext
        · change 𝟙 _ ≫ ((twoFibreProductMapId.{u, u + 1} (f.vcomp g) t a₀.as).hom.app px).fst =
            ((twoFibreProductMapId.{u, u + 1} f qY a₀.as).hom.app x).fst ≫ 𝟙 _ ≫ 𝟙 _
          rw [(twoFibreProductMapId_app.{u, u + 1} (f.vcomp g) t a₀.as px).1,
            (twoFibreProductMapId_app.{u, u + 1} f qY a₀.as x).1, Category.id_comp]
          simp only [Category.comp_id]
          rfl
        · have hq := congrArg CategoricalPullback.Hom.snd
            (Pseudofunctor.StrongTrans.naturality_id_hom_app q a₀ x.snd)
          rw [CategoricalPullback.comp_snd] at hq
          have hinv : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} g t).mapId a₀).inv.toNatTrans.app
              ((q.app a₀).toFunctor.obj x.snd)).snd ≫
              ((schemeStack T).toSchPseudofunctor.mapId { as := a₀.as }).hom.toNatTrans.app px.snd = 𝟙 _ := by
            erw [(twoFibreProductMapId_app.{u, u + 1} g t a₀.as
              ((q.app a₀).toFunctor.obj x.snd)).2.2.2]
            exact Cat.Hom.inv_hom_id_toNatTrans_app
              ((schemeStack T).toSchPseudofunctor.mapId { as := a₀.as }) _
          change ((q.naturality (𝟙 a₀)).hom.toNatTrans.app x.snd).snd ≫
              ((twoFibreProductMapId.{u, u + 1} (f.vcomp g) t a₀.as).hom.app px).snd =
            ((q.app a₀).toFunctor.map
              ((twoFibreProductMapId.{u, u + 1} f qY a₀.as).hom.app x).snd).snd ≫ 𝟙 _ ≫ 𝟙 _
          rw [(twoFibreProductMapId_app.{u, u + 1} (f.vcomp g) t a₀.as px).2.1,
            (twoFibreProductMapId_app.{u, u + 1} f qY a₀.as x).2.1, hq, Category.assoc, hinv]
          simp only [Category.comp_id]
          erw [Category.comp_id]
      naturality_comp := fun {a₀ b₀ c₀} w₁ w₂ => by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
        let px : CategoricalPullback ((f.vcomp g).app a₀).toFunctor (t.app a₀).toFunctor :=
          ⟨x.fst, ((q.app a₀).toFunctor.obj x.snd).snd,
            (g.app a₀).toFunctor.mapIso x.iso ≪≫ ((q.app a₀).toFunctor.obj x.snd).iso⟩
        apply CategoricalPullback.hom_ext
        · change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} (f.vcomp g) t w₁.as w₂.as (w₁.as ≫ w₂.as) rfl).hom.app px).fst =
            ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f qY w₁.as w₂.as (w₁.as ≫ w₂.as) rfl).hom.app x).fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
              (X.map w₂).toFunctor.map (𝟙 _) ≫ 𝟙 _
          rw [(twoFibreProductMapComp_app.{u, u + 1} (f.vcomp g) t w₁.as w₂.as px).1,
            (twoFibreProductMapComp_app.{u, u + 1} f qY w₁.as w₂.as x).1,
            CategoryTheory.Functor.map_id, Category.id_comp]
          simp only [Category.comp_id]
          erw [Category.comp_id, Category.comp_id, Category.comp_id, Category.comp_id]
        · have hq := congrArg CategoricalPullback.Hom.snd
            (Pseudofunctor.StrongTrans.naturality_comp_hom_app q w₁ w₂ x.snd)
          rw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd,
            CategoricalPullback.comp_snd] at hq
          have hinv : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} g t).mapComp w₁ w₂).inv.toNatTrans.app
              ((q.app a₀).toFunctor.obj x.snd)).snd ≫
              ((schemeStack T).toSchPseudofunctor.mapComp w₁.as.toLoc w₂.as.toLoc).hom.toNatTrans.app px.snd = 𝟙 _ := by
            have := congrArg CategoricalPullback.Hom.snd
              (Cat.Hom.inv_hom_id_toNatTrans_app ((TauCeti.Stack.twoFiberProduct.{u + 1, u} g t).mapComp w₁ w₂)
                ((q.app a₀).toFunctor.obj x.snd))
            rw [CategoricalPullback.comp_snd] at this
            erw [(twoFibreProductMapComp_app.{u, u + 1} g t w₁.as w₂.as
              ((q.app a₀).toFunctor.obj x.snd)).2.1] at this
            exact this
          change ((q.naturality (w₁ ≫ w₂)).hom.toNatTrans.app x.snd).snd ≫
              ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} (f.vcomp g) t w₁.as w₂.as (w₁.as ≫ w₂.as) rfl).hom.app px).snd =
            ((q.app c₀).toFunctor.map
              ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f qY w₁.as w₂.as (w₁.as ≫ w₂.as) rfl).hom.app x).snd).snd ≫ 𝟙 _ ≫
            ((q.naturality w₂).hom.toNatTrans.app
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f qY w₁.as).obj x).snd).snd ≫ 𝟙 _ ≫
            ((schemeStack T).toSchPseudofunctor.map w₂).toFunctor.map
              ((q.naturality w₁).hom.toNatTrans.app x.snd).snd ≫ 𝟙 _
          rw [(twoFibreProductMapComp_app.{u, u + 1} (f.vcomp g) t w₁.as w₂.as px).2.1,
            (twoFibreProductMapComp_app.{u, u + 1} f qY w₁.as w₂.as x).2.1,
            hq, Category.assoc, Category.assoc, Category.assoc, hinv]
          simp only [Category.comp_id, Category.id_comp]
          erw [Category.comp_id]
          rfl }
  pbMap

set_option backward.isDefEq.respectTransparency false in
/-- The canonical strong transformation `X ×_Z h_T ⟶ Y ×_Z h_T` induced by
`f : X ⟶ Y` over `Z`. Ported from `twoFibreProductCompMap` (for stacks in
groupoids, `pushforward_descends/proper_composition/twoFibreProductCompMap`)
to arbitrary pseudofunctors on schemes. -/
@[blueprint "dmStacks_twoFiberProductCompMapGen"]
private noncomputable def twoFiberProductCompMapGen {X Y Z : SchPseudofunctor.{u}}
    (f : X.StrongTrans Y) (g : Y.StrongTrans Z) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z) :
    (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (Pseudofunctor.StrongTrans.vcomp f g) t).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g t) where
  app b :=
    Cat.Hom.ofFunctor
      { obj := fun x => ⟨(f.app b).toFunctor.obj x.fst, x.snd, x.iso⟩
        map := fun k => ⟨(f.app b).toFunctor.map k.fst, k.snd, k.w⟩
        map_id := fun _ => by
          apply CategoricalPullback.hom_ext
          · exact CategoryTheory.Functor.map_id _ _
          · rfl
        map_comp := fun _ _ => by
          apply CategoricalPullback.hom_ext
          · exact CategoryTheory.Functor.map_comp _ _ _
          · rfl }
  naturality {a b} u :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (f.naturality u)).app x.fst) (Iso.refl _) (by
          dsimp only [Iso.refl_hom]
          erw [CategoryTheory.Functor.map_id, Category.comp_id,
            twoFibreProduct_map_obj_iso_hom.{u, u + 1}, twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
          have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app f g u x.fst
          exact (Category.assoc _ _ _).symm.trans
            (congrArg (fun k => k ≫ (Z.map u).toFunctor.map x.iso.hom ≫
              (t.naturality u).inv.toNatTrans.app x.snd) hc.symm)))
      (fun {x y} k => by
        apply CategoricalPullback.hom_ext
        · exact (Cat.Hom.toNatIso (f.naturality u)).hom.naturality k.fst
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))
  naturality_naturality {a b u v} η := by
    obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext <;> simp
  naturality_id a := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext
    · simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapId'_eq_mapId]
      change (f.naturality (𝟙 a)).hom.toNatTrans.app x.fst ≫
          (Y.mapId a).hom.toNatTrans.app ((f.app a).toFunctor.obj x.fst) = _
      rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, Category.assoc,
        Cat.Hom.inv_hom_id_toNatTrans_app]
      exact Category.comp_id _
    · simp only [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapId'_eq_mapId]
      rfl
  naturality_comp {a b c} u v := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext
    · simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapComp'_eq_mapComp]
      change (f.naturality (u ≫ v)).hom.toNatTrans.app x.fst ≫
          (Y.mapComp u v).hom.toNatTrans.app ((f.app a).toFunctor.obj x.fst) =
        (f.app c).toFunctor.map ((X.mapComp u v).hom.toNatTrans.app x.fst) ≫
          (f.naturality v).hom.toNatTrans.app ((X.map u).toFunctor.obj x.fst) ≫
          (Y.map v).toFunctor.map ((f.naturality u).hom.toNatTrans.app x.fst)
      rw [Pseudofunctor.StrongTrans.naturality_comp_hom_app, Category.assoc, Category.assoc,
        Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
      erw [Category.comp_id]
    · simp only [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapComp'_eq_mapComp]
      erw [Category.comp_id]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- The transport of representing spaces preserves a scheme property on the chosen étale presentation. -/
@[blueprint "dmStacks_twoFiberProductPastingMap_spaceRep_transfer"]
private theorem twoFiberProductPastingMap_spaceRep_transfer
    {X Y Z : SchPseudofunctor.{u}}
    (f : X.StrongTrans Y) (g : Y.StrongTrans Z) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z)
    {U : Scheme.{u}}
    (q : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g t))
    (P : MorphismProperty Scheme.{u}) (S : Scheme.{u})
    (s : (schemeStack S).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Pseudofunctor.StrongTrans.vcomp f g) t))
    (R : SpaceRep q (s.vcomp (twoFiberProductCompMapGen f g t)))
    (hR : HoldsViaSome P R.toBase) :
    ∃ R' : SpaceRep (twoFiberProductPastingMap f g t q) s,
      HoldsViaSome P R'.toBase := by
  obtain ⟨πR, hP⟩ := hR
  let compMap := twoFiberProductCompMapGen f g t
  let pbMap := twoFiberProductPastingMap f g t q
  let qY : (schemeStack U).toSchPseudofunctor.StrongTrans Y :=
    q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t)
  let sY : (schemeStack S).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} g t) :=
    s.vcomp compMap
  have hsubR : ∀ (B : Scheme.{u})
      {x₁ x₂ : CategoricalPullback (q.app ⟨Opposite.op B⟩).toFunctor (sY.app ⟨Opposite.op B⟩).toFunctor}
      (φ ψ : x₁ ⟶ x₂), φ = ψ := fun B _ _ φ ψ =>
    let : (R.equiv (Opposite.op B)).IsEquivalence := R.isEquivalence (Opposite.op B)
    (R.equiv (Opposite.op B)).inv.map_injective (Subsingleton.elim _ _)
  let F (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (q.app ⟨b⟩).toFunctor (sY.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (pbMap.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
    { obj := fun z =>
        ⟨⟨((s.app ⟨b⟩).toFunctor.obj z.snd).fst, z.fst,
          (CategoricalPullback.π₁ _ _).mapIso z.iso.symm⟩,
         z.snd,
         CategoricalPullback.mkIso (Iso.refl _)
          ((CategoricalPullback.π₂ _ _).mapIso z.iso) (by
            have hw := z.iso.hom.w
            change (g.app ⟨b⟩).toFunctor.map z.iso.hom.fst ≫
                ((s.app ⟨b⟩).toFunctor.obj z.snd).iso.hom =
              ((q.app ⟨b⟩).toFunctor.obj z.fst).iso.hom ≫
                (t.app ⟨b⟩).toFunctor.map z.iso.hom.snd at hw
            change ((f.vcomp g).app ⟨b⟩).toFunctor.map (𝟙 _) ≫
                ((s.app ⟨b⟩).toFunctor.obj z.snd).iso.hom =
              ((g.app ⟨b⟩).toFunctor.map z.iso.inv.fst ≫
                ((q.app ⟨b⟩).toFunctor.obj z.fst).iso.hom) ≫
                (t.app ⟨b⟩).toFunctor.map z.iso.hom.snd
            rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, ← hw,
              ← Category.assoc, ← CategoryTheory.Functor.map_comp,
              show z.iso.inv.fst ≫ z.iso.hom.fst = 𝟙 _ from
                congrArg CategoricalPullback.Hom.fst z.iso.inv_hom_id,
              CategoryTheory.Functor.map_id, Category.id_comp])⟩
      map := fun {z₁ z₂} φ =>
        ⟨⟨((s.app ⟨b⟩).toFunctor.map φ.snd).fst, φ.fst, by
            have h1 := congrArg CategoricalPullback.Hom.fst φ.w
            rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at h1
            change ((q.app ⟨b⟩).toFunctor.map φ.fst).fst ≫ z₂.iso.hom.fst =
              z₁.iso.hom.fst ≫ (f.app ⟨b⟩).toFunctor.map
                ((s.app ⟨b⟩).toFunctor.map φ.snd).fst at h1
            have hinv1 : z₁.iso.inv.fst ≫ z₁.iso.hom.fst = 𝟙 _ :=
              congrArg CategoricalPullback.Hom.fst z₁.iso.inv_hom_id
            have hinv2 : z₂.iso.hom.fst ≫ z₂.iso.inv.fst = 𝟙 _ :=
              congrArg CategoricalPullback.Hom.fst z₂.iso.hom_inv_id
            change (f.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map φ.snd).fst ≫
                z₂.iso.inv.fst =
              z₁.iso.inv.fst ≫ ((q.app ⟨b⟩).toFunctor.map φ.fst).fst
            calc (f.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map φ.snd).fst ≫ z₂.iso.inv.fst
                = (z₁.iso.inv.fst ≫ z₁.iso.hom.fst) ≫
                    (f.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map φ.snd).fst ≫
                    z₂.iso.inv.fst := by rw [hinv1, Category.id_comp]
              _ = z₁.iso.inv.fst ≫ (z₁.iso.hom.fst ≫
                    (f.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map φ.snd).fst) ≫
                    z₂.iso.inv.fst := by rw [Category.assoc, Category.assoc]
              _ = z₁.iso.inv.fst ≫ (((q.app ⟨b⟩).toFunctor.map φ.fst).fst ≫
                    z₂.iso.hom.fst) ≫ z₂.iso.inv.fst := by rw [← h1]
              _ = z₁.iso.inv.fst ≫ ((q.app ⟨b⟩).toFunctor.map φ.fst).fst := by
                    rw [Category.assoc, hinv2, Category.comp_id]⟩,
         φ.snd,
         by
           apply CategoricalPullback.hom_ext
           · exact (Category.comp_id _).trans (Category.id_comp _).symm
           · have h2 := congrArg CategoricalPullback.Hom.snd φ.w
             exact h2⟩
      map_id := fun z => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · have h := congrArg CategoricalPullback.Hom.fst ((s.app ⟨b⟩).toFunctor.map_id z.snd)
            exact h
          · rfl
        · rfl
      map_comp := fun φ ψ => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · have h := congrArg CategoricalPullback.Hom.fst
              ((s.app ⟨b⟩).toFunctor.map_comp φ.snd ψ.snd)
            exact h
          · rfl
        · rfl }
  let G (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (pbMap.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (q.app ⟨b⟩).toFunctor (sY.app ⟨b⟩).toFunctor :=
    { obj := fun y =>
        ⟨y.fst.snd, y.snd,
         CategoricalPullback.mkIso
          (y.fst.iso.symm ≪≫ (f.app ⟨b⟩).toFunctor.mapIso
            ((CategoricalPullback.π₁ _ _).mapIso y.iso))
          ((CategoricalPullback.π₂ _ _).mapIso y.iso)
          (by
            have hw := y.iso.hom.w
            change (g.app ⟨b⟩).toFunctor.map ((f.app ⟨b⟩).toFunctor.map y.iso.hom.fst) ≫
                ((s.app ⟨b⟩).toFunctor.obj y.snd).iso.hom =
              ((g.app ⟨b⟩).toFunctor.map y.fst.iso.hom ≫
                ((q.app ⟨b⟩).toFunctor.obj y.fst.snd).iso.hom) ≫
                (t.app ⟨b⟩).toFunctor.map y.iso.hom.snd at hw
            change (g.app ⟨b⟩).toFunctor.map
                (y.fst.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map y.iso.hom.fst) ≫
                ((s.app ⟨b⟩).toFunctor.obj y.snd).iso.hom =
              ((q.app ⟨b⟩).toFunctor.obj y.fst.snd).iso.hom ≫
                (t.app ⟨b⟩).toFunctor.map y.iso.hom.snd
            rw [CategoryTheory.Functor.map_comp, Category.assoc, hw, ← Category.assoc,
              ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
              CategoryTheory.Functor.map_id, Category.id_comp])⟩
      map := fun {y₁ y₂} φ =>
        ⟨φ.fst.snd, φ.snd, by
          apply CategoricalPullback.hom_ext
          · have h1 := φ.fst.w
            change (f.app ⟨b⟩).toFunctor.map φ.fst.fst ≫ y₂.fst.iso.hom =
              y₁.fst.iso.hom ≫ ((q.app ⟨b⟩).toFunctor.map φ.fst.snd).fst at h1
            have h2 := congrArg CategoricalPullback.Hom.fst φ.w
            rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at h2
            change φ.fst.fst ≫ y₂.iso.hom.fst =
              y₁.iso.hom.fst ≫ ((s.app ⟨b⟩).toFunctor.map φ.snd).fst at h2
            change ((q.app ⟨b⟩).toFunctor.map φ.fst.snd).fst ≫
                (y₂.fst.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map y₂.iso.hom.fst) =
              (y₁.fst.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map y₁.iso.hom.fst) ≫
                (f.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map φ.snd).fst
            rw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← h2,
              CategoryTheory.Functor.map_comp, ← Category.assoc]
            have h1' : y₁.fst.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map φ.fst.fst =
                ((q.app ⟨b⟩).toFunctor.map φ.fst.snd).fst ≫ y₂.fst.iso.inv := by
              calc y₁.fst.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map φ.fst.fst
                  = y₁.fst.iso.inv ≫ ((f.app ⟨b⟩).toFunctor.map φ.fst.fst ≫
                      y₂.fst.iso.hom) ≫ y₂.fst.iso.inv := by
                        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
                _ = y₁.fst.iso.inv ≫ (y₁.fst.iso.hom ≫
                      ((q.app ⟨b⟩).toFunctor.map φ.fst.snd).fst) ≫ y₂.fst.iso.inv := by
                        rw [h1]
                _ = ((q.app ⟨b⟩).toFunctor.map φ.fst.snd).fst ≫ y₂.fst.iso.inv := by
                      rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
            rw [← h1', Category.assoc]
          · have h2 := congrArg CategoricalPullback.Hom.snd φ.w
            exact h2⟩
      map_id := fun _ => by apply CategoricalPullback.hom_ext <;> rfl
      map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> rfl }
  let e (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (q.app ⟨b⟩).toFunctor (sY.app ⟨b⟩).toFunctor ≌
        CategoricalPullback (pbMap.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
    CategoryTheory.Equivalence.mk (F b) (G b)
      (NatIso.ofComponents
        (fun z => CategoricalPullback.mkIso (Iso.refl z.fst) (Iso.refl z.snd) (by
          apply CategoricalPullback.hom_ext
          · change ((q.app ⟨b⟩).toFunctor.map (𝟙 _)).fst ≫
              (z.iso.hom.fst ≫ (f.app ⟨b⟩).toFunctor.map (𝟙 _)) =
              z.iso.hom.fst ≫ (f.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map (𝟙 _)).fst
            rw [(q.app ⟨b⟩).toFunctor.map_id, (s.app ⟨b⟩).toFunctor.map_id]
            change 𝟙 _ ≫ (z.iso.hom.fst ≫ (f.app ⟨b⟩).toFunctor.map (𝟙 _)) =
              z.iso.hom.fst ≫ (f.app ⟨b⟩).toFunctor.map (𝟙 _)
            rw [(f.app ⟨b⟩).toFunctor.map_id, Category.id_comp]
          · change ((q.app ⟨b⟩).toFunctor.map (𝟙 _)).snd ≫ z.iso.hom.snd =
              z.iso.hom.snd ≫ ((s.app ⟨b⟩).toFunctor.map (𝟙 _)).snd
            rw [(q.app ⟨b⟩).toFunctor.map_id, (s.app ⟨b⟩).toFunctor.map_id]
            erw [Category.id_comp, Category.comp_id]))
        (fun _ => hsubR b.unop _ _))
      (NatIso.ofComponents
        (fun y => CategoricalPullback.mkIso
          (CategoricalPullback.mkIso ((CategoricalPullback.π₁ _ _).mapIso y.iso.symm)
            (Iso.refl y.fst.snd) (by
              change (f.app ⟨b⟩).toFunctor.map y.iso.inv.fst ≫ y.fst.iso.hom =
                ((f.app ⟨b⟩).toFunctor.map y.iso.inv.fst ≫ y.fst.iso.hom) ≫
                  ((q.app ⟨b⟩).toFunctor.map (𝟙 _)).fst
              rw [(q.app ⟨b⟩).toFunctor.map_id]
              exact (Category.comp_id _).symm))
          (Iso.refl y.snd)
          (by
            apply CategoricalPullback.hom_ext
            · change y.iso.inv.fst ≫ y.iso.hom.fst =
                𝟙 _ ≫ ((s.app ⟨b⟩).toFunctor.map (𝟙 _)).fst
              rw [(s.app ⟨b⟩).toFunctor.map_id, Category.id_comp]
              exact congrArg CategoricalPullback.Hom.fst y.iso.inv_hom_id
            · change ((q.app ⟨b⟩).toFunctor.map (𝟙 _)).snd ≫ y.iso.hom.snd =
                y.iso.hom.snd ≫ ((s.app ⟨b⟩).toFunctor.map (𝟙 _)).snd
              rw [(q.app ⟨b⟩).toFunctor.map_id, (s.app ⟨b⟩).toFunctor.map_id]
              erw [Category.id_comp, Category.comp_id]))
        (fun {y₁ y₂} φ => by
          apply CategoricalPullback.hom_ext
          · apply CategoricalPullback.hom_ext
            · change ((s.app ⟨b⟩).toFunctor.map φ.snd).fst ≫ y₂.iso.inv.fst =
                y₁.iso.inv.fst ≫ φ.fst.fst
              have h1 := congrArg CategoricalPullback.Hom.fst φ.w
              rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at h1
              change φ.fst.fst ≫ y₂.iso.hom.fst =
                y₁.iso.hom.fst ≫ ((s.app ⟨b⟩).toFunctor.map φ.snd).fst at h1
              have hinv1 : y₁.iso.inv.fst ≫ y₁.iso.hom.fst = 𝟙 _ :=
                congrArg CategoricalPullback.Hom.fst y₁.iso.inv_hom_id
              have hinv2 : y₂.iso.hom.fst ≫ y₂.iso.inv.fst = 𝟙 _ :=
                congrArg CategoricalPullback.Hom.fst y₂.iso.hom_inv_id
              calc ((s.app ⟨b⟩).toFunctor.map φ.snd).fst ≫ y₂.iso.inv.fst
                  = (y₁.iso.inv.fst ≫ y₁.iso.hom.fst) ≫
                      ((s.app ⟨b⟩).toFunctor.map φ.snd).fst ≫ y₂.iso.inv.fst := by
                        rw [hinv1, Category.id_comp]
                _ = y₁.iso.inv.fst ≫ (y₁.iso.hom.fst ≫
                      ((s.app ⟨b⟩).toFunctor.map φ.snd).fst) ≫ y₂.iso.inv.fst := by
                        rw [Category.assoc, Category.assoc]
                _ = y₁.iso.inv.fst ≫ (φ.fst.fst ≫ y₂.iso.hom.fst) ≫ y₂.iso.inv.fst := by
                      rw [← h1]
                _ = y₁.iso.inv.fst ≫ φ.fst.fst := by
                      rw [Category.assoc, hinv2]
                      erw [Category.comp_id]
            · exact (Category.comp_id _).trans (Category.id_comp _).symm
          · exact (Category.comp_id _).trans (Category.id_comp _).symm))
  have hsubPB : ∀ (b : Scheme.{u}ᵒᵖ)
      {y₁ y₂ : CategoricalPullback (pbMap.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor}
      (φ ψ : y₁ ⟶ y₂), φ = ψ := fun b _ _ φ ψ =>
    (e b).inverse.map_injective (hsubR b.unop _ _)
  let natG {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') :
      G b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q sY w ≅ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pbMap s w ⋙ G b' :=
    NatIso.ofComponents
      (fun y => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        apply CategoricalPullback.hom_ext
        · have hqY_hom : (qY.naturality w.toLoc).hom.toNatTrans.app y.fst.snd =
              ((q.naturality w.toLoc).hom.toNatTrans.app y.fst.snd).fst :=
            (Pseudofunctor.StrongTrans.comp_naturality_hom_app q
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t) w.toLoc y.fst.snd).trans (Category.comp_id _)
          have hsY_inv : ((sY.naturality w.toLoc).inv.toNatTrans.app y.snd).fst =
              (f.naturality w.toLoc).inv.toNatTrans.app ((s.app ⟨b⟩).toFunctor.obj y.snd).fst ≫
                (f.app ⟨b'⟩).toFunctor.map
                  (((s.naturality w.toLoc).inv.toNatTrans.app y.snd).fst) := by
            have hcomp := congrArg CategoricalPullback.Hom.fst
              (Pseudofunctor.StrongTrans.comp_naturality_hom_app s compMap w.toLoc y.snd)
            have hinv1 := congrArg CategoricalPullback.Hom.fst
              (Cat.Hom.hom_inv_id_toNatTrans_app (sY.naturality w.toLoc) y.snd)
            rw [CategoricalPullback.comp_fst] at hinv1
            have hcomp' : ((sY.naturality w.toLoc).hom.toNatTrans.app y.snd).fst =
                (f.app ⟨b'⟩).toFunctor.map
                  (((s.naturality w.toLoc).hom.toNatTrans.app y.snd).fst) ≫
                  (f.naturality w.toLoc).hom.toNatTrans.app
                    ((s.app ⟨b⟩).toFunctor.obj y.snd).fst := hcomp
            have hcancel :
                ((sY.naturality w.toLoc).hom.toNatTrans.app y.snd).fst ≫
                  ((f.naturality w.toLoc).inv.toNatTrans.app
                      ((s.app ⟨b⟩).toFunctor.obj y.snd).fst ≫
                    (f.app ⟨b'⟩).toFunctor.map
                      (((s.naturality w.toLoc).inv.toNatTrans.app y.snd).fst)) = 𝟙 _ := by
              rw [hcomp', Category.assoc, ← Category.assoc
                  ((f.naturality w.toLoc).hom.toNatTrans.app _),
                Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp,
                ← CategoryTheory.Functor.map_comp,
                show ((s.naturality w.toLoc).hom.toNatTrans.app y.snd).fst ≫
                    ((s.naturality w.toLoc).inv.toNatTrans.app y.snd).fst = 𝟙 _ from
                  congrArg CategoricalPullback.Hom.fst
                    (Cat.Hom.hom_inv_id_toNatTrans_app (s.naturality w.toLoc) y.snd),
                CategoryTheory.Functor.map_id]
              rfl
            have : IsIso ((sY.naturality w.toLoc).hom.toNatTrans.app y.snd).fst :=
              ⟨⟨((sY.naturality w.toLoc).inv.toNatTrans.app y.snd).fst, hinv1,
                congrArg CategoricalPullback.Hom.fst
                  (Cat.Hom.inv_hom_id_toNatTrans_app (sY.naturality w.toLoc) y.snd)⟩⟩
            exact (cancel_epi ((sY.naturality w.toLoc).hom.toNatTrans.app y.snd).fst).mp
              (hinv1.trans hcancel.symm)
          have hfu_inv : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f qY w).obj y.fst).iso.inv =
              (qY.naturality w.toLoc).hom.toNatTrans.app y.fst.snd ≫
                (Y.map w.toLoc).toFunctor.map y.fst.iso.inv ≫
                (f.naturality w.toLoc).inv.toNatTrans.app y.fst.fst := by
            have hhom := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f qY w y.fst
            change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f qY w).obj y.fst).iso.hom = _ at hhom
            have hcan :
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f qY w).obj y.fst).iso.hom ≫
                  ((qY.naturality w.toLoc).hom.toNatTrans.app y.fst.snd ≫
                    (Y.map w.toLoc).toFunctor.map y.fst.iso.inv ≫
                    (f.naturality w.toLoc).inv.toNatTrans.app y.fst.fst) = 𝟙 _ := by
              rw [hhom, Category.assoc, Category.assoc, ← Category.assoc
                  ((qY.naturality w.toLoc).inv.toNatTrans.app _),
                Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp,
                ← Category.assoc ((Y.map w.toLoc).toFunctor.map _),
                ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                CategoryTheory.Functor.map_id, Category.id_comp,
                Cat.Hom.hom_inv_id_toNatTrans_app]
              rfl
            exact (cancel_epi ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f qY w).obj y.fst).iso.hom).mp
              ((Iso.hom_inv_id _).trans hcan.symm)
          have hfnat :
              (f.naturality w.toLoc).inv.toNatTrans.app y.fst.fst ≫
                (f.app ⟨b'⟩).toFunctor.map
                  ((X.map w.toLoc).toFunctor.map y.iso.hom.fst) =
              (Y.map w.toLoc).toFunctor.map
                  ((f.app ⟨b⟩).toFunctor.map y.iso.hom.fst) ≫
                (f.naturality w.toLoc).inv.toNatTrans.app
                  ((s.app ⟨b⟩).toFunctor.obj y.snd).fst :=
            ((Cat.Hom.toNatIso (f.naturality w.toLoc)).inv.naturality y.iso.hom.fst).symm
          have hpb_fst : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pbMap s w).obj y).iso.hom.fst =
              (X.map w.toLoc).toFunctor.map y.iso.hom.fst ≫
                ((s.naturality w.toLoc).inv.toNatTrans.app y.snd).fst := by
            have h := congrArg CategoricalPullback.Hom.fst
              (twoFibreProduct_map_obj_iso_hom.{u, u + 1} pbMap s w y)
            rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at h
            exact h.trans (by
              change 𝟙 _ ≫ _ = _
              exact Category.id_comp _)
          have hq_fst : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q sY w).obj ((G b).obj y)).iso.hom.fst =
              ((q.naturality w.toLoc).hom.toNatTrans.app y.fst.snd).fst ≫
                (Y.map w.toLoc).toFunctor.map
                  (y.fst.iso.inv ≫ (f.app ⟨b⟩).toFunctor.map y.iso.hom.fst) ≫
                ((sY.naturality w.toLoc).inv.toNatTrans.app y.snd).fst := by
            have h := congrArg CategoricalPullback.Hom.fst
              (twoFibreProduct_map_obj_iso_hom.{u, u + 1} q sY w ((G b).obj y))
            rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at h
            exact h
          change ((q.app ⟨b'⟩).toFunctor.map (𝟙 _)).fst ≫
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f qY w).obj y.fst).iso.inv ≫
                (f.app ⟨b'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pbMap s w).obj y).iso.hom.fst) =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q sY w).obj ((G b).obj y)).iso.hom.fst ≫
              ((sY.app ⟨b'⟩).toFunctor.map (𝟙 _)).fst
          rw [(q.app ⟨b'⟩).toFunctor.map_id, (sY.app ⟨b'⟩).toFunctor.map_id]
          erw [Category.id_comp, Category.comp_id]
          rw [hfu_inv, hqY_hom, hpb_fst, hq_fst, hsY_inv,
            CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          simp only [Category.assoc]
          congr 2
          rw [← Category.assoc ((f.naturality w.toLoc).inv.toNatTrans.app y.fst.fst),
            hfnat, Category.assoc]
        · have hsY_inv_snd : ((sY.naturality w.toLoc).inv.toNatTrans.app y.snd).snd =
              ((s.naturality w.toLoc).inv.toNatTrans.app y.snd).snd := by
            have hcomp := congrArg CategoricalPullback.Hom.snd
              (Pseudofunctor.StrongTrans.comp_naturality_hom_app s compMap w.toLoc y.snd)
            have hinv1 := congrArg CategoricalPullback.Hom.snd
              (Cat.Hom.hom_inv_id_toNatTrans_app (sY.naturality w.toLoc) y.snd)
            have hinv2 := congrArg CategoricalPullback.Hom.snd
              (Cat.Hom.hom_inv_id_toNatTrans_app (s.naturality w.toLoc) y.snd)
            rw [CategoricalPullback.comp_snd] at hinv1 hinv2
            have hcomp' : ((sY.naturality w.toLoc).hom.toNatTrans.app y.snd).snd =
                ((s.naturality w.toLoc).hom.toNatTrans.app y.snd).snd :=
              hcomp.trans (Category.comp_id _)
            have : IsIso ((sY.naturality w.toLoc).hom.toNatTrans.app y.snd).snd :=
              ⟨⟨((sY.naturality w.toLoc).inv.toNatTrans.app y.snd).snd, hinv1,
                congrArg CategoricalPullback.Hom.snd
                  (Cat.Hom.inv_hom_id_toNatTrans_app (sY.naturality w.toLoc) y.snd)⟩⟩
            exact (cancel_epi ((sY.naturality w.toLoc).hom.toNatTrans.app y.snd).snd).mp
              (hinv1.trans (hcomp' ▸ hinv2).symm)
          have hpb_snd : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pbMap s w).obj y).iso.hom.snd =
              ((q.naturality w.toLoc).hom.toNatTrans.app y.fst.snd).snd ≫
                ((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.map y.iso.hom.snd ≫
                ((s.naturality w.toLoc).inv.toNatTrans.app y.snd).snd := by
            have h := congrArg CategoricalPullback.Hom.snd
              (twoFibreProduct_map_obj_iso_hom.{u, u + 1} pbMap s w y)
            rw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd] at h
            exact h
          have hq_snd : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q sY w).obj ((G b).obj y)).iso.hom.snd =
              ((q.naturality w.toLoc).hom.toNatTrans.app y.fst.snd).snd ≫
                ((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.map y.iso.hom.snd ≫
                ((sY.naturality w.toLoc).inv.toNatTrans.app y.snd).snd := by
            have h := congrArg CategoricalPullback.Hom.snd
              (twoFibreProduct_map_obj_iso_hom.{u, u + 1} q sY w ((G b).obj y))
            rw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd] at h
            exact h
          change ((q.app ⟨b'⟩).toFunctor.map (𝟙 _)).snd ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pbMap s w).obj y).iso.hom.snd =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q sY w).obj ((G b).obj y)).iso.hom.snd ≫
              ((sY.app ⟨b'⟩).toFunctor.map (𝟙 _)).snd
          rw [(q.app ⟨b'⟩).toFunctor.map_id, (sY.app ⟨b'⟩).toFunctor.map_id]
          erw [Category.id_comp, Category.comp_id]
          rw [hpb_snd, hq_snd, hsY_inv_snd]))
      (fun _ => hsubR b'.unop _ _)
  let natF {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') :
      (e b).functor ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pbMap s w ≅
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q sY w ⋙ (e b').functor :=
    NatIso.ofComponents
      (fun z =>
        (e b').counitIso.symm.app ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pbMap s w).obj ((e b).functor.obj z)) ≪≫
          (e b').functor.mapIso ((natG w).symm.app ((e b).functor.obj z)) ≪≫
          (e b').functor.mapIso ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q sY w).mapIso ((e b).unitIso.symm.app z)))
      (fun _ => hsubPB b' _ _)
  let R' : SpaceRep pbMap s :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ (e b).functor
      isEquivalence := fun b =>
        let : (R.equiv b).IsEquivalence := R.isEquivalence b
        inferInstance
      naturality := fun {b b'} w =>
        NatIso.ofComponents
          (fun x =>
            (e b').functor.mapIso ((R.naturality w).app x) ≪≫
              (natF w).symm.app ((R.equiv b).obj x))
          (fun _ => hsubPB b' _ _) }
  have hbase : R'.toBase = R.toBase := by ext b x; rfl
  exact ⟨R', πR, by rw [hbase]; exact hP⟩

/-- For groupoid-valued X, the pasting map is representably étale and surjective when the given atlas is. -/
@[blueprint "dmStacks_twoFiberProductPastingMap_isRepresentable_of_isGroupoidValued"]
private theorem twoFiberProductPastingMap_isRepresentable_of_isGroupoidValued
    {X Y Z : SchPseudofunctor.{u}}
    (f : X.StrongTrans Y) (g : Y.StrongTrans Z) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z)
    {U : Scheme.{u}}
    (q : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g t))
    (hqE : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqS : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (hX : IsGroupoidValued X) :
    IsRepresentableWith (HoldsViaSome @Etale) (twoFiberProductPastingMap f g t q) ∧
      IsRepresentableWith (HoldsViaSome @Surjective) (twoFiberProductPastingMap f g t q) := by
  refine ⟨⟨?_, ?_, fun S s => ?_⟩, ⟨?_, ?_, fun S s => ?_⟩⟩
  · intro B
    letI := hX B
    letI := HodgeAtoms.Stack.isGroupoid (yoneda.obj U) B
    infer_instance
  · intro B
    letI := hX B
    letI := HodgeAtoms.Stack.isGroupoid (yoneda.obj T) B
    infer_instance
  · obtain ⟨R, hR⟩ := hqE.2.2 S (s.vcomp (twoFiberProductCompMapGen f g t))
    exact twoFiberProductPastingMap_spaceRep_transfer f g t q @Etale S s R hR
  · intro B
    letI := hX B
    letI := HodgeAtoms.Stack.isGroupoid (yoneda.obj U) B
    infer_instance
  · intro B
    letI := hX B
    letI := HodgeAtoms.Stack.isGroupoid (yoneda.obj T) B
    infer_instance
  · obtain ⟨R, hR⟩ := hqS.2.2 S (s.vcomp (twoFiberProductCompMapGen f g t))
    exact twoFiberProductPastingMap_spaceRep_transfer f g t q @Surjective S s R hR

/-- Pasting the two étale surjective atlases produces an atlas of the composite with the prescribed projection. -/
@[blueprint "dmStacks_twoFiberProduct_pasting_atlas"]
private theorem twoFiberProduct_pasting_atlas {X Y Z : SchPseudofunctor.{u}}
    (f : X.StrongTrans Y) (g : Y.StrongTrans Z) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z)
    {U : Scheme.{u}}
    (q : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g t))
    (hqE : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqS : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (hX : IsGroupoidValued X)
    {A : Scheme.{u}}
    (a : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f
        (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t))))
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a) :
    ∃ p : (schemeStack A).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (Pseudofunctor.StrongTrans.vcomp f g) t),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p ∧
        Nonempty (@CategoryTheory.Iso _
          CategoryTheory.Pseudofunctor.StrongTrans.homCategory
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (Pseudofunctor.StrongTrans.vcomp f g) t))
          ((a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
              (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t)))).vcomp
            (q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g t)))) := by
  obtain ⟨hpbE, hpbS⟩ := twoFiberProductPastingMap_isRepresentable_of_isGroupoidValued f g t q hqE hqS hX
  let pbMap := twoFiberProductPastingMap f g t q
  let p := a.vcomp pbMap
  have hpE : IsRepresentableWith (HoldsViaSome @Etale) p :=
    ⟨haE.1, hpbE.2.1, fun S s => by
      obtain ⟨R, hR⟩ := hpbE.2.2 S s
      obtain ⟨Q⟩ := compositeRepresentation a pbMap haE S s R
      exact ⟨Q, compositeProjectionEtale a pbMap haE S s R hR Q⟩⟩
  have hpS : IsRepresentableWith (HoldsViaSome @Surjective) p :=
    compositionRepresentableSurjective a pbMap haE haS hpbS
  refine ⟨p, hpE, hpS, ⟨?_⟩⟩
  let qY : (schemeStack U).toSchPseudofunctor.StrongTrans Y :=
    q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t)
  let aSnd : (schemeStack A).toSchPseudofunctor.StrongTrans
      (schemeStack U).toSchPseudofunctor :=
    a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f qY)
  let qW : (schemeStack U).toSchPseudofunctor.StrongTrans
      (schemeStack T).toSchPseudofunctor :=
    q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g t)
  refine Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))) ?_
  intro a₀ b₀ w
  ext x
  have h1 := Pseudofunctor.StrongTrans.comp_naturality_hom_app p
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.vcomp g) t) w x
  have h2 : (p.naturality w).hom.toNatTrans.app x =
      (pbMap.app b₀).toFunctor.map ((a.naturality w).hom.toNatTrans.app x) ≫
        (pbMap.naturality w).hom.toNatTrans.app ((a.app a₀).toFunctor.obj x) :=
    Pseudofunctor.StrongTrans.comp_naturality_hom_app a pbMap w x
  have h3 := Pseudofunctor.StrongTrans.comp_naturality_hom_app aSnd qW w x
  have h4 := Pseudofunctor.StrongTrans.comp_naturality_hom_app a
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f qY) w x
  have h5 := Pseudofunctor.StrongTrans.comp_naturality_hom_app q
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g t) w ((a.app a₀).toFunctor.obj x).snd
  change 𝟙 _ ≫ ((aSnd.vcomp qW).naturality w).hom.toNatTrans.app x =
    ((p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.vcomp g) t)).naturality w).hom.toNatTrans.app x ≫
      ((schemeStack T).toSchPseudofunctor.map w).toFunctor.map (𝟙 _)
  rw [Category.id_comp, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  conv_rhs => erw [h1]
  conv_lhs => erw [h3]
  change (qW.app b₀).toFunctor.map
      (((a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f qY)).naturality w).hom.toNatTrans.app x) ≫
    ((q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g t)).naturality w).hom.toNatTrans.app
      ((a.app a₀).toFunctor.obj x).snd = _
  conv_lhs => erw [h4, h5]
  change ((q.app b₀).toFunctor.map (((a.naturality w).hom.toNatTrans.app x).snd ≫ 𝟙 _)).snd ≫
      (((q.naturality w).hom.toNatTrans.app ((a.app a₀).toFunctor.obj x).snd).snd ≫ 𝟙 _) =
    ((p.naturality w).hom.toNatTrans.app x).snd ≫ 𝟙 _
  simp only [Category.comp_id]
  rw [h2]
  dsimp [pbMap, twoFiberProductPastingMap]
  erw [CategoricalPullback.comp_snd, Category.comp_id]
  rfl

/-- A composite admits an étale surjective atlas on each scheme base change when the source is groupoid-valued and the two factors have the atlas clauses of pure relative dimension. -/
@[blueprint "dmStacks_comp_exists_atlas"]
theorem dmStacks_comp_exists_atlas {X Y Z : SchPseudofunctor.{u}}
    (f : X.StrongTrans Y) (g : Y.StrongTrans Z) {n m : ℕ}
    (hX : IsGroupoidValued X)
    (hn : IsPureRelativeDimensionDMStacks f n)
    (hm : IsPureRelativeDimensionDMStacks g m)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z) :
    ∃ (U : Scheme.{u})
      (p : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (Pseudofunctor.StrongTrans.vcomp f g) t)),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p := by
  obtain ⟨V, q, hqE, hqS⟩ := (hm T t).1
  obtain ⟨W, a, haE, haS⟩ := (hn V
    (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t))).1
  obtain ⟨p, hpE, hpS, -⟩ :=
    twoFiberProduct_pasting_atlas f g t q hqE hqS hX a haE haS
  exact ⟨W, p, hpE, hpS⟩

end HodgeAtoms.Stack
