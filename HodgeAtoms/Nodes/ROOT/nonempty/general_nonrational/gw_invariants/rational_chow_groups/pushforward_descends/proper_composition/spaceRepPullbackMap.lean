module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.twoFibreProductCompMap
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

section Helpers

open Opposite Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- Given an étale atlas `u : h_U ⟶ Y ×_Z h_T`, a smooth atlas `A : h_{A.U} ⟶ X ×_Z h_T`, and an
algebraic-space representation `R₁` of `h_U ×_{Y ×_Z h_T} h_{A.U}`, the induced morphism
`R₁.space ⟶ X ×_Y h_U`. -/
noncomputable def spaceRepPullbackMap {X Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Z)
    {U : Scheme.{u}} (u : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} q t))
    (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} (p.vcomp q) t))
    (R₁ : SpaceRep u (A.map.vcomp (twoFibreProductCompMap p q t))) :
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₁.space).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} p (u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t))) where
  app b :=
    Cat.Hom.ofFunctor
      { obj := fun x =>
          let r := (R₁.equiv b.as).obj x
          ⟨((A.map.app b).toFunctor.obj r.snd).fst, r.fst,
            ⟨r.iso.inv.fst, r.iso.hom.fst,
              congrArg CategoricalPullback.Hom.fst r.iso.inv_hom_id,
              congrArg CategoricalPullback.Hom.fst r.iso.hom_inv_id⟩⟩
        map := fun {x₁ x₂} k =>
          let r₁ := (R₁.equiv b.as).obj x₁
          let r₂ := (R₁.equiv b.as).obj x₂
          let kr := (R₁.equiv b.as).map k
          ⟨((A.map.app b).toFunctor.map kr.snd).fst, kr.fst, by
            have h1 := congrArg CategoricalPullback.Hom.fst kr.w
            rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at h1
            have hi1 : r₁.iso.inv.fst ≫ r₁.iso.hom.fst = 𝟙 _ :=
              congrArg CategoricalPullback.Hom.fst r₁.iso.inv_hom_id
            have hi2 : r₂.iso.hom.fst ≫ r₂.iso.inv.fst = 𝟙 _ :=
              congrArg CategoricalPullback.Hom.fst r₂.iso.hom_inv_id
            change (p.app b).toFunctor.map ((A.map.app b).toFunctor.map kr.snd).fst ≫
                r₂.iso.inv.fst =
              r₁.iso.inv.fst ≫ ((u.app b).toFunctor.map kr.fst).fst
            calc
              (p.app b).toFunctor.map ((A.map.app b).toFunctor.map kr.snd).fst ≫ r₂.iso.inv.fst
                  = (r₁.iso.inv.fst ≫ r₁.iso.hom.fst) ≫
                      (p.app b).toFunctor.map ((A.map.app b).toFunctor.map kr.snd).fst ≫
                        r₂.iso.inv.fst := by rw [hi1, Category.id_comp]
              _ = r₁.iso.inv.fst ≫
                    (r₁.iso.hom.fst ≫
                      (p.app b).toFunctor.map ((A.map.app b).toFunctor.map kr.snd).fst) ≫
                    r₂.iso.inv.fst := by simp only [Category.assoc]
              _ = r₁.iso.inv.fst ≫
                    (((u.app b).toFunctor.map kr.fst).fst ≫ r₂.iso.hom.fst) ≫
                    r₂.iso.inv.fst := by erw [← h1]
              _ = r₁.iso.inv.fst ≫ ((u.app b).toFunctor.map kr.fst).fst := by
                    rw [Category.assoc, hi2, Category.comp_id]⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext
          · have h1 := congrArg CategoricalPullback.Hom.snd ((R₁.equiv b.as).map_id x)
            change ((A.map.app b).toFunctor.map ((R₁.equiv b.as).map (𝟙 x)).snd).fst = 𝟙 _
            rw [h1]
            exact congrArg CategoricalPullback.Hom.fst
              ((A.map.app b).toFunctor.map_id ((R₁.equiv b.as).obj x).snd)
          · exact congrArg CategoricalPullback.Hom.fst ((R₁.equiv b.as).map_id x)
        map_comp := fun k₁ k₂ => by
          apply CategoricalPullback.hom_ext
          · have h1 := congrArg CategoricalPullback.Hom.snd ((R₁.equiv b.as).map_comp k₁ k₂)
            change ((A.map.app b).toFunctor.map ((R₁.equiv b.as).map (k₁ ≫ k₂)).snd).fst = _
            rw [h1, CategoricalPullback.comp_snd, CategoryTheory.Functor.map_comp]
            rfl
          · exact congrArg CategoricalPullback.Hom.fst ((R₁.equiv b.as).map_comp k₁ k₂) }
  naturality {a b} w :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun x =>
        let r := (R₁.equiv a.as).obj x
        let x' := ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₁.space).map w).toFunctor.obj x
        let r' := (R₁.equiv b.as).obj x'
        let nr := (R₁.naturality w.as).app x
        let isoFst : ((A.map.app b).toFunctor.obj r'.snd).fst ≅
            (X.toSchPseudofunctor.map w).toFunctor.obj ((A.map.app a).toFunctor.obj r.snd).fst :=
          (CategoricalPullback.π₁ _ _).mapIso
              ((A.map.app b).toFunctor.mapIso ((CategoricalPullback.π₂ _ _).mapIso nr)) ≪≫
            (CategoricalPullback.π₁ _ _).mapIso ((Cat.Hom.toNatIso (A.map.naturality w)).app r.snd)
        let isoSnd : r'.fst ≅ ((schemeStack U).toSchPseudofunctor.map w).toFunctor.obj r.fst :=
          (CategoricalPullback.π₁ _ _).mapIso nr
        CategoricalPullback.mkIso isoFst isoSnd (by
          let aY := A.map.vcomp (twoFibreProductCompMap p q t)
          let y := u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)
          have hnr := congrArg CategoricalPullback.Hom.fst nr.hom.w
          rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at hnr
          have hru := twoFibreProduct_map_obj_iso_hom.{u, u + 1} u aY w.as r
          have hy_hom : (y.naturality w).hom.toNatTrans.app r.fst =
              ((u.naturality w).hom.toNatTrans.app r.fst).fst :=
            (Pseudofunctor.StrongTrans.comp_naturality_hom_app u
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t) w r.fst).trans (Category.comp_id _)
          have hy_inv : (y.naturality w).inv.toNatTrans.app r.fst =
              ((u.naturality w).inv.toNatTrans.app r.fst).fst := by
            have h1 := congrArg CategoricalPullback.Hom.fst
              (Cat.Hom.hom_inv_id_toNatTrans_app (u.naturality w) r.fst)
            rw [CategoricalPullback.comp_fst] at h1
            have h2 := Cat.Hom.inv_hom_id_toNatTrans_app (y.naturality w) r.fst
            calc
              (y.naturality w).inv.toNatTrans.app r.fst
                  = (y.naturality w).inv.toNatTrans.app r.fst ≫
                      (((u.naturality w).hom.toNatTrans.app r.fst).fst ≫
                        ((u.naturality w).inv.toNatTrans.app r.fst).fst) := by
                    rw [h1]; exact (Category.comp_id _).symm
              _ = ((y.naturality w).inv.toNatTrans.app r.fst ≫
                    (y.naturality w).hom.toNatTrans.app r.fst) ≫
                    ((u.naturality w).inv.toNatTrans.app r.fst).fst := by
                    rw [← hy_hom, Category.assoc]
              _ = ((u.naturality w).inv.toNatTrans.app r.fst).fst := by
                    rw [h2, Category.id_comp]
          have haY_hom : ((aY.naturality w).hom.toNatTrans.app r.snd).fst =
              (p.app b).toFunctor.map (((A.map.naturality w).hom.toNatTrans.app r.snd).fst) ≫
                (p.naturality w).hom.toNatTrans.app ((A.map.app a).toFunctor.obj r.snd).fst := by
            have hc := congrArg CategoricalPullback.Hom.fst
              (Pseudofunctor.StrongTrans.comp_naturality_hom_app A.map
                (twoFibreProductCompMap p q t) w r.snd)
            rw [CategoricalPullback.comp_fst] at hc
            exact hc
          have haY_inv_hom : ((aY.naturality w).inv.toNatTrans.app r.snd).fst ≫
              ((aY.naturality w).hom.toNatTrans.app r.snd).fst = 𝟙 _ := by
            have h := congrArg CategoricalPullback.Hom.fst
              (Cat.Hom.inv_hom_id_toNatTrans_app (aY.naturality w) r.snd)
            rw [CategoricalPullback.comp_fst] at h
            exact h
          have hri1 : r'.iso.inv.fst ≫ r'.iso.hom.fst = 𝟙 _ :=
            congrArg CategoricalPullback.Hom.fst r'.iso.inv_hom_id
          have hrmap : (Y.toSchPseudofunctor.map w).toFunctor.map r.iso.hom.fst ≫
              (Y.toSchPseudofunctor.map w).toFunctor.map r.iso.inv.fst = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp]
            have h := congrArg CategoricalPullback.Hom.fst r.iso.hom_inv_id
            exact (congrArg (Y.toSchPseudofunctor.map w).toFunctor.map h).trans
              ((Y.toSchPseudofunctor.map w).toFunctor.map_id _)
          have hru_fst : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} u aY w.as).obj r).iso.hom.fst =
              (y.naturality w).hom.toNatTrans.app r.fst ≫
                (Y.toSchPseudofunctor.map w).toFunctor.map r.iso.hom.fst ≫
                  ((aY.naturality w).inv.toNatTrans.app r.snd).fst := by
            have h := congrArg CategoricalPullback.Hom.fst hru
            rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at h
            erw [← hy_hom] at h
            exact h
          have hru_prod : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} u aY w.as).obj r).iso.hom.fst ≫
              (p.app b).toFunctor.map (((A.map.naturality w).hom.toNatTrans.app r.snd).fst) ≫
                (p.naturality w).hom.toNatTrans.app ((A.map.app a).toFunctor.obj r.snd).fst ≫
                (Y.toSchPseudofunctor.map w).toFunctor.map r.iso.inv.fst ≫
                (y.naturality w).inv.toNatTrans.app r.fst = 𝟙 _ := by
            rw [hru_fst, Category.assoc, Category.assoc]
            rw [← Category.assoc ((p.app b).toFunctor.map _), ← haY_hom]
            rw [← Category.assoc ((aY.naturality w).inv.toNatTrans.app r.snd).fst,
              haY_inv_hom, Category.id_comp]
            rw [← Category.assoc ((Y.toSchPseudofunctor.map w).toFunctor.map r.iso.hom.fst),
              hrmap, Category.id_comp]
            exact Cat.Hom.hom_inv_id_toNatTrans_app (y.naturality w) r.fst
          erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1} p y w.as]
          dsimp only [isoFst, isoSnd, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
            CategoricalPullback.π₁_map, CategoricalPullback.π₂_map]
          rw [CategoryTheory.Functor.map_comp, Category.assoc]
          calc
            (p.app b).toFunctor.map ((A.map.app b).toFunctor.map nr.hom.snd).fst ≫
                (p.app b).toFunctor.map (((A.map.naturality w).hom.toNatTrans.app r.snd).fst) ≫
                (p.naturality w).hom.toNatTrans.app ((A.map.app a).toFunctor.obj r.snd).fst ≫
                (Y.toSchPseudofunctor.map w).toFunctor.map r.iso.inv.fst ≫
                (y.naturality w).inv.toNatTrans.app r.fst
                = (r'.iso.inv.fst ≫ r'.iso.hom.fst) ≫
                    (p.app b).toFunctor.map ((A.map.app b).toFunctor.map nr.hom.snd).fst ≫
                    (p.app b).toFunctor.map (((A.map.naturality w).hom.toNatTrans.app r.snd).fst) ≫
                    (p.naturality w).hom.toNatTrans.app ((A.map.app a).toFunctor.obj r.snd).fst ≫
                    (Y.toSchPseudofunctor.map w).toFunctor.map r.iso.inv.fst ≫
                    (y.naturality w).inv.toNatTrans.app r.fst := by rw [hri1, Category.id_comp]
            _ = r'.iso.inv.fst ≫
                  (r'.iso.hom.fst ≫
                    (p.app b).toFunctor.map ((A.map.app b).toFunctor.map nr.hom.snd).fst) ≫
                  (p.app b).toFunctor.map (((A.map.naturality w).hom.toNatTrans.app r.snd).fst) ≫
                  (p.naturality w).hom.toNatTrans.app ((A.map.app a).toFunctor.obj r.snd).fst ≫
                  (Y.toSchPseudofunctor.map w).toFunctor.map r.iso.inv.fst ≫
                  (y.naturality w).inv.toNatTrans.app r.fst := by simp only [Category.assoc]
            _ = r'.iso.inv.fst ≫
                  (((u.app b).toFunctor.map nr.hom.fst).fst ≫
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} u aY w.as).obj r).iso.hom.fst) ≫
                  (p.app b).toFunctor.map (((A.map.naturality w).hom.toNatTrans.app r.snd).fst) ≫
                  (p.naturality w).hom.toNatTrans.app ((A.map.app a).toFunctor.obj r.snd).fst ≫
                  (Y.toSchPseudofunctor.map w).toFunctor.map r.iso.inv.fst ≫
                  (y.naturality w).inv.toNatTrans.app r.fst := by erw [← hnr]; rfl
            _ = r'.iso.inv.fst ≫ ((u.app b).toFunctor.map nr.hom.fst).fst ≫
                  (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} u aY w.as).obj r).iso.hom.fst ≫
                    (p.app b).toFunctor.map (((A.map.naturality w).hom.toNatTrans.app r.snd).fst) ≫
                    (p.naturality w).hom.toNatTrans.app ((A.map.app a).toFunctor.obj r.snd).fst ≫
                    (Y.toSchPseudofunctor.map w).toFunctor.map r.iso.inv.fst ≫
                    (y.naturality w).inv.toNatTrans.app r.fst) := by simp only [Category.assoc]
            _ = r'.iso.inv.fst ≫ ((u.app b).toFunctor.map nr.hom.fst).fst := by
                  erw [hru_prod, Category.comp_id]))
      (fun {x₁ x₂} k => by
        obtain ⟨⟨a₁⟩⟩ := x₁
        obtain ⟨⟨a₂⟩⟩ := x₂
        have heq : a₁ = a₂ := hom_eq R₁.space k
        subst heq
        have hk : k = 𝟙 _ := by
          obtain ⟨⟨T₀⟩⟩ := a
          exact Subsingleton.elim _ _
        subst hk
        simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]))
  naturality_naturality {a b w₁ w₂} η := by
    obtain rfl : w₁ = w₂ := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext <;> simp
  naturality_id a := by
    have hsub : ∀ {G : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
        {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} G).obj ⟨b⟩} (f g : x ⟶ y), f = g := by
      intro G b; obtain ⟨S⟩ := b; exact fun _ _ => Subsingleton.elim _ _
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext
    · simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapId'_eq_mapId]
      have hA := congrArg CategoricalPullback.Hom.fst
        (Pseudofunctor.StrongTrans.naturality_id_hom_app A.map a ((R₁.equiv a.as).obj x).snd)
      rw [CategoricalPullback.comp_fst] at hA
      have hsub_snd :
          ((R₁.naturality (𝟙 a.as)).hom.app x).snd =
            ((R₁.equiv a.as).map
              (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₁.space).mapId a).hom.toNatTrans.app x)).snd ≫
              (((schemeStack A.U).toSchPseudofunctor.mapId a).inv.toNatTrans.app
                ((R₁.equiv a.as).obj x).snd) := hsub _ _
      have key : (((A.map.app a).toFunctor.map ((R₁.naturality (𝟙 a.as)).hom.app x).snd).fst ≫
          ((A.map.naturality (𝟙 a)).hom.toNatTrans.app ((R₁.equiv a.as).obj x).snd).fst) ≫
          (X.toSchPseudofunctor.mapId a).hom.toNatTrans.app
            ((A.map.app a).toFunctor.obj ((R₁.equiv a.as).obj x).snd).fst =
        ((A.map.app a).toFunctor.map
          ((R₁.equiv a.as).map
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₁.space).mapId a).hom.toNatTrans.app x)).snd).fst := by
        rw [hsub_snd, CategoryTheory.Functor.map_comp, CategoricalPullback.comp_fst,
          Category.assoc, Category.assoc]
        have hA' : ((A.map.naturality (𝟙 a)).hom.toNatTrans.app ((R₁.equiv a.as).obj x).snd).fst ≫
            (X.toSchPseudofunctor.mapId a).hom.toNatTrans.app
              ((A.map.app a).toFunctor.obj ((R₁.equiv a.as).obj x).snd).fst =
            ((A.map.app a).toFunctor.map
              (((schemeStack A.U).toSchPseudofunctor.mapId a).hom.toNatTrans.app
                ((R₁.equiv a.as).obj x).snd)).fst := by
          have h1 := congrArg (· ≫ (X.toSchPseudofunctor.mapId a).hom.toNatTrans.app
            ((A.map.app a).toFunctor.obj ((R₁.equiv a.as).obj x).snd).fst) hA
          simp [TauCeti.Stack.twoFiberProduct] at h1
          rw [Pseudofunctor.mapId'_eq_mapId] at h1
          exact h1.trans ((congrArg (fun k => _ ≫ k)
            (Cat.Hom.inv_hom_id_toNatTrans_app (X.toSchPseudofunctor.mapId a) _)).trans
              (Category.comp_id _))
        rw [hA', ← CategoricalPullback.comp_fst, ← CategoryTheory.Functor.map_comp,
          Cat.Hom.inv_hom_id_toNatTrans_app]
        erw [CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      simp only [Category.assoc] at key
      exact key
    · exact hsub _ _
  naturality_comp {a b c} w₁ w₂ := by
    have hsub : ∀ {G : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
        {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} G).obj ⟨b⟩} (f g : x ⟶ y), f = g := by
      intro G b; obtain ⟨S⟩ := b; exact fun _ _ => Subsingleton.elim _ _
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext
    · simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapComp'_eq_mapComp]
      let r := (R₁.equiv a.as).obj x
      let x₁ := ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₁.space).map w₁).toFunctor.obj x
      let r₁ := (R₁.equiv b.as).obj x₁
      have hA := congrArg CategoricalPullback.Hom.fst
        (Pseudofunctor.StrongTrans.naturality_comp_hom_app A.map w₁ w₂ r.snd)
      rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst,
        CategoricalPullback.comp_fst] at hA
      have hA' : ((A.map.naturality (w₁ ≫ w₂)).hom.toNatTrans.app r.snd).fst ≫
          (X.toSchPseudofunctor.mapComp w₁ w₂).hom.toNatTrans.app
            ((A.map.app a).toFunctor.obj r.snd).fst =
          ((A.map.app c).toFunctor.map
            (((schemeStack A.U).toSchPseudofunctor.mapComp w₁ w₂).hom.toNatTrans.app r.snd)).fst ≫
          ((A.map.naturality w₂).hom.toNatTrans.app
            (((schemeStack A.U).toSchPseudofunctor.map w₁).toFunctor.obj r.snd)).fst ≫
          (X.toSchPseudofunctor.map w₂).toFunctor.map
            (((A.map.naturality w₁).hom.toNatTrans.app r.snd).fst) := by
        have h1 := congrArg (· ≫ (X.toSchPseudofunctor.mapComp w₁ w₂).hom.toNatTrans.app
          ((A.map.app a).toFunctor.obj r.snd).fst) hA
        rw [Category.assoc, Category.assoc, Category.assoc] at h1
        erw [(twoFibreProductMapComp_app.{u, u + 1} (p.vcomp q) t w₁.as w₂.as _).2.2.1,
          Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id] at h1
        exact h1
      have hnat2 := congrArg CategoricalPullback.Hom.fst
        ((Cat.Hom.toNatIso (A.map.naturality w₂)).hom.naturality
          ((R₁.naturality w₁.as).hom.app x).snd)
      rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at hnat2
      have hsub_snd :
          ((R₁.naturality (w₁.as ≫ w₂.as)).hom.app x).snd ≫
            (((schemeStack A.U).toSchPseudofunctor.mapComp w₁ w₂).hom.toNatTrans.app r.snd) =
          ((R₁.equiv c.as).map
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₁.space).mapComp w₁ w₂).hom.toNatTrans.app x)).snd ≫
            ((R₁.naturality w₂.as).hom.app x₁).snd ≫
            ((schemeStack A.U).toSchPseudofunctor.map w₂).toFunctor.map
              ((R₁.naturality w₁.as).hom.app x).snd := hsub _ _
      have key : (((A.map.app c).toFunctor.map ((R₁.naturality (w₁.as ≫ w₂.as)).hom.app x).snd).fst ≫
          ((A.map.naturality (w₁ ≫ w₂)).hom.toNatTrans.app r.snd).fst) ≫
          (X.toSchPseudofunctor.mapComp w₁ w₂).hom.toNatTrans.app
            ((A.map.app a).toFunctor.obj r.snd).fst =
        ((A.map.app c).toFunctor.map
          ((R₁.equiv c.as).map
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₁.space).mapComp w₁ w₂).hom.toNatTrans.app x)).snd).fst ≫
          (((A.map.app c).toFunctor.map ((R₁.naturality w₂.as).hom.app x₁).snd).fst ≫
            ((A.map.naturality w₂).hom.toNatTrans.app r₁.snd).fst) ≫
          (X.toSchPseudofunctor.map w₂).toFunctor.map
            (((A.map.app b).toFunctor.map ((R₁.naturality w₁.as).hom.app x).snd).fst ≫
              ((A.map.naturality w₁).hom.toNatTrans.app r.snd).fst) := by
        rw [Category.assoc, hA', ← Category.assoc, ← CategoricalPullback.comp_fst,
          ← CategoryTheory.Functor.map_comp, hsub_snd,
          CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          CategoricalPullback.comp_fst, CategoricalPullback.comp_fst,
          CategoryTheory.Functor.map_comp]
        simp only [Category.assoc]
        congr 2
        rw [← Category.assoc _ ((A.map.naturality w₂).hom.toNatTrans.app _).fst]
        erw [hnat2]
        simp only [Category.assoc]
        rfl
      simp only [Category.assoc, CategoryTheory.Functor.map_comp] at key
      exact key
    · exact hsub _ _

end Helpers

end HodgeAtoms.Stack

end
