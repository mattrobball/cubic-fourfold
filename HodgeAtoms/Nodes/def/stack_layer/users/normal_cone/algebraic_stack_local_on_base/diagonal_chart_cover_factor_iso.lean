module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism from a scheme to the space representing a 2-fibre product `h_U x_G h_T`
factors through the two projections compatibly: with `r` the composite of the morphism
with the first projection to `U`, the composites of the induced maps to `U` and to `T`
with the legs of the cospan are isomorphic. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_factor_iso"]
theorem diagonal_chart_cover_factor_iso {G : SchPseudofunctor.{u}} {U T W : Scheme.{u}}
    {f : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) (a : yoneda.obj W ⟶ R.space) :
    ∃ r : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor,
      r = (ofPresheafHom (a ≫ R.toSource) :
        (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor) ∧
      Nonempty (@CategoryTheory.Iso ((schemeStack W).toSchPseudofunctor ⟶ G)
        (Bicategory.homCategory (schemeStack W).toSchPseudofunctor G)
        ((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase))) :
          (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ t)
        (r ≫ f)) := by
  refine ⟨(ofPresheafHom (a ≫ R.toSource) :
    (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor), rfl, ⟨?_⟩⟩
  refine Pseudofunctor.StrongTrans.isoMk (fun X => ?_) ?_
  · refine Cat.Hom.isoMk (NatIso.ofComponents (fun w => ?_) ?_)
    · -- component iso at w
      have hsnd : ((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).app X).toFunctor.obj w =
          (R.objOf (a.app X.as (Pseudofunctor.ofPresheaf.objEquiv X.as w))).snd := by
        refine EquivLike.injective (Pseudofunctor.ofPresheaf.objEquiv X.as) ?_
        refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
          (α := yoneda.map (yoneda.preimage (a ≫ R.toBase))) (M := w)).trans ?_
        rw [← R.toBase_app, yoneda.map_preimage]
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      have hfst : ((ofPresheafHom (a ≫ R.toSource)).app X).toFunctor.obj w =
          (R.objOf (a.app X.as (Pseudofunctor.ofPresheaf.objEquiv X.as w))).fst := by
        refine EquivLike.injective (Pseudofunctor.ofPresheaf.objEquiv X.as) ?_
        refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
          (α := a ≫ R.toSource) (M := w)).trans ?_
        change _ = Pseudofunctor.ofPresheaf.objEquiv X.as
          ((R.equiv X.as).obj (show ULift.{u + 1} (Discrete (R.space.obj X.as)) from
            ⟨⟨a.app X.as (Pseudofunctor.ofPresheaf.objEquiv X.as w)⟩⟩)).fst
        rw [← R.toSource_app]
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      exact eqToIso (congrArg (t.app ⟨X.as⟩).toFunctor.obj hsnd) ≪≫
        (R.objOf (a.app X.as (Pseudofunctor.ofPresheaf.objEquiv X.as w))).iso.symm ≪≫
        eqToIso (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfst)
    · intro w w' φ
      obtain rfl : w = w' := by
        rcases w with ⟨⟨w⟩⟩; rcases w' with ⟨⟨w'⟩⟩
        exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom φ)
      have hφ : φ = 𝟙 w := by
        let w' : ULift.{u + 1} (Discrete ((yoneda.obj W).obj X.as)) := w
        exact Subsingleton.elim (α := w'.down ⟶ w'.down) φ (𝟙 _)
      rw [hφ, CategoryTheory.Functor.map_id, Category.id_comp]
      exact ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm
  · -- naturality
    intro X Y u
    ext w
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app]
    rw [Cat.whiskerLeft_app, Cat.whiskerRight_app]
    have hnat_f := Pseudofunctor.StrongTrans.comp_naturality_hom_app
      ((ofPresheafHom (a ≫ R.toSource) :
        (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)) f u w
    have hnat_t := Pseudofunctor.StrongTrans.comp_naturality_hom_app
      ((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase))) :
        (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)) t u w
    erw [hnat_f, hnat_t]
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
      Iso.trans_hom, Iso.symm_hom]
    dsimp only [eqToIso]
    set wY := ((schemeStack W).toSchPseudofunctor.map u).toFunctor.obj w with hwYdef
    set pX := a.app X.as (Pseudofunctor.ofPresheaf.objEquiv X.as w) with hpXdef
    set pY := a.app Y.as (Pseudofunctor.ofPresheaf.objEquiv Y.as wY) with hpYdef
    set OX := R.objOf pX with hOXdef
    set OY := R.objOf pY with hOYdef
    -- The comparison isomorphism in the pullback at `Y` induced by `R.naturality`.
    have hwYpt : Pseudofunctor.ofPresheaf.objEquiv Y.as wY =
        (yoneda.obj W).map u.as (Pseudofunctor.ofPresheaf.objEquiv X.as w) :=
      congrArg (Pseudofunctor.ofPresheaf.objEquiv Y.as)
        (Pseudofunctor.ofPresheaf_map_obj (P := yoneda.obj W) u w)
    have hα : pY = R.space.map u.as pX := by
      rw [hpYdef, hwYpt]
      exact a.naturality_apply u.as _
    let η : OY ≅ (TauCeti.Stack.twoFiberProduct.map f t u.as).obj OX :=
      (R.equiv Y.as).mapIso (eqToIso (congrArg (fun z => ULift.up (Discrete.mk z)) hα)) ≪≫
        (R.naturality u.as).app (show ULift.{u + 1} (Discrete (R.space.obj X.as)) from ⟨⟨pX⟩⟩)
    have hηw := η.hom.w
    have h2fp := HodgeAtoms.Stack.twoFibreProduct_map_obj_iso_hom.{u, u + 1} f t u.as OX
    have hcore : OY.iso.inv ≫ (f.app ⟨Y.as⟩).toFunctor.map η.hom.fst ≫
          (f.naturality u).hom.toNatTrans.app OX.fst =
      (t.app ⟨Y.as⟩).toFunctor.map η.hom.snd ≫
        (t.naturality u).hom.toNatTrans.app OX.snd ≫
        (G.map u).toFunctor.map OX.iso.inv := by
      have h1 := congrArg (fun φ => OY.iso.inv ≫ φ ≫
        (t.naturality u).hom.toNatTrans.app OX.snd ≫
        (G.map u).toFunctor.map OX.iso.inv) hηw
      erw [h2fp] at h1
      have hcb : (G.map u).toFunctor.map OX.iso.hom ≫
          (G.map u).toFunctor.map OX.iso.inv = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      repeat erw [Category.assoc] at h1
      erw [Cat.Hom.inv_hom_id_toNatTrans_app_assoc, Iso.inv_hom_id_assoc] at h1
      erw [hcb, Category.comp_id] at h1
      exact h1
    -- Component equalities at `X` and at `Y` (as in the component proof above).
    have hsndX : ((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).app X).toFunctor.obj w =
        OX.snd := by
      refine EquivLike.injective (Pseudofunctor.ofPresheaf.objEquiv X.as) ?_
      refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (α := yoneda.map (yoneda.preimage (a ≫ R.toBase))) (M := w)).trans ?_
      rw [← R.toBase_app, yoneda.map_preimage]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hpXdef]
    have hfstX : ((ofPresheafHom (a ≫ R.toSource)).app X).toFunctor.obj w = OX.fst := by
      refine EquivLike.injective (Pseudofunctor.ofPresheaf.objEquiv X.as) ?_
      refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (α := a ≫ R.toSource) (M := w)).trans ?_
      change _ = Pseudofunctor.ofPresheaf.objEquiv X.as
        ((R.equiv X.as).obj (show ULift.{u + 1} (Discrete (R.space.obj X.as)) from ⟨⟨pX⟩⟩)).fst
      rw [← R.toSource_app]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hpXdef]
    have hsndY : ((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).app Y).toFunctor.obj wY =
        OY.snd := by
      refine EquivLike.injective (Pseudofunctor.ofPresheaf.objEquiv Y.as) ?_
      refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (α := yoneda.map (yoneda.preimage (a ≫ R.toBase))) (M := wY)).trans ?_
      rw [← R.toBase_app, yoneda.map_preimage]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hpYdef]
    have hfstY : ((ofPresheafHom (a ≫ R.toSource)).app Y).toFunctor.obj wY = OY.fst := by
      refine EquivLike.injective (Pseudofunctor.ofPresheaf.objEquiv Y.as) ?_
      refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (α := a ≫ R.toSource) (M := wY)).trans ?_
      change _ = Pseudofunctor.ofPresheaf.objEquiv Y.as
        ((R.equiv Y.as).obj (show ULift.{u + 1} (Discrete (R.space.obj Y.as)) from ⟨⟨pY⟩⟩)).fst
      rw [← R.toSource_app]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hpYdef]
    -- The presheaf naturalities and `η` components are equalities in discrete fibres.
    have her : ((ofPresheafHom (a ≫ R.toSource)).app Y).toFunctor.obj wY =
        ((schemeStack U).toSchPseudofunctor.map u).toFunctor.obj
          (((ofPresheafHom (a ≫ R.toSource)).app X).toFunctor.obj w) :=
      congrArg (fun z => ULift.up (Discrete.mk z))
        (Pseudofunctor.ofPresheaf.eq_of_hom
          (((ofPresheafHom (a ≫ R.toSource)).naturality u).hom.toNatTrans.app w))
    have heη : OY.fst =
        ((schemeStack U).toSchPseudofunctor.map u).toFunctor.obj OX.fst :=
      congrArg (fun z => ULift.up (Discrete.mk z))
        (Pseudofunctor.ofPresheaf.eq_of_hom η.hom.fst)
    have herT : ((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).app Y).toFunctor.obj wY =
        ((schemeStack T).toSchPseudofunctor.map u).toFunctor.obj
          (((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).app X).toFunctor.obj w) :=
      congrArg (fun z => ULift.up (Discrete.mk z))
        (Pseudofunctor.ofPresheaf.eq_of_hom
          (((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).naturality u).hom.toNatTrans.app w))
    have heηT : OY.snd =
        ((schemeStack T).toSchPseudofunctor.map u).toFunctor.obj OX.snd :=
      congrArg (fun z => ULift.up (Discrete.mk z))
        (Pseudofunctor.ofPresheaf.eq_of_hom η.hom.snd)
    have subDisc : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
        {x y : (Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (m n : x ⟶ y), m = n := by
      intro P b x y m n
      rcases m with ⟨hm⟩; rcases n with ⟨hn⟩; rfl
    have hfη' : (f.app ⟨Y.as⟩).toFunctor.map
          (((ofPresheafHom (a ≫ R.toSource)).naturality u).hom.toNatTrans.app w) =
        eqToHom (congrArg (f.app ⟨Y.as⟩).toFunctor.obj hfstY) ≫
          (f.app ⟨Y.as⟩).toFunctor.map η.hom.fst ≫
          eqToHom (congrArg (f.app ⟨Y.as⟩).toFunctor.obj
            (congrArg ((schemeStack U).toSchPseudofunctor.map u).toFunctor.obj hfstX)).symm := by
      have hr1 : ((ofPresheafHom (a ≫ R.toSource)).naturality u).hom.toNatTrans.app w =
          eqToHom her := subDisc _ _
      have hη1 : η.hom.fst = eqToHom heη := subDisc _ _
      rw [hr1, hη1]
      erw [eqToHom_map, eqToHom_trans, eqToHom_trans]
      exact rfl
    have hgη' : (t.app ⟨Y.as⟩).toFunctor.map
          (((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).naturality u).hom.toNatTrans.app w) =
        eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj hsndY) ≫
          (t.app ⟨Y.as⟩).toFunctor.map η.hom.snd ≫
          eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj
            (congrArg ((schemeStack T).toSchPseudofunctor.map u).toFunctor.obj hsndX)).symm := by
      have hr1 : ((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).naturality u).hom.toNatTrans.app w =
          eqToHom herT := subDisc _ _
      have hη1 : η.hom.snd = eqToHom heηT := subDisc _ _
      rw [hr1, hη1]
      erw [eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_trans]
      exact rfl
    have hfnat : eqToHom (congrArg (f.app ⟨Y.as⟩).toFunctor.obj
          (congrArg ((schemeStack U).toSchPseudofunctor.map u).toFunctor.obj hfstX)) ≫
        (f.naturality u).hom.toNatTrans.app OX.fst =
      (f.naturality u).hom.toNatTrans.app
          (((ofPresheafHom (a ≫ R.toSource)).app X).toFunctor.obj w) ≫
        eqToHom (congrArg (G.map u).toFunctor.obj
          (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)) := by
      have h := (f.naturality u).hom.toNatTrans.naturality (eqToHom hfstX)
      calc eqToHom (congrArg (f.app ⟨Y.as⟩).toFunctor.obj
              (congrArg ((schemeStack U).toSchPseudofunctor.map u).toFunctor.obj hfstX)) ≫
            (f.naturality u).hom.toNatTrans.app OX.fst
          = (f.app ⟨Y.as⟩).toFunctor.map
              (((schemeStack U).toSchPseudofunctor.map u).toFunctor.map (eqToHom hfstX)) ≫
            (f.naturality u).hom.toNatTrans.app OX.fst := by
            erw [eqToHom_map]
            exact rfl
        _ = (((schemeStack U).toSchPseudofunctor.map u).toFunctor ⋙
              (f.app ⟨Y.as⟩).toFunctor).map (eqToHom hfstX) ≫
            (f.naturality u).hom.toNatTrans.app OX.fst := by
            erw [CategoryTheory.Functor.comp_map]
        _ = (f.naturality u).hom.toNatTrans.app
              (((ofPresheafHom (a ≫ R.toSource)).app X).toFunctor.obj w) ≫
            ((f.app ⟨X.as⟩).toFunctor ⋙ (G.map u).toFunctor).map (eqToHom hfstX) := h
        _ = (f.naturality u).hom.toNatTrans.app
              (((ofPresheafHom (a ≫ R.toSource)).app X).toFunctor.obj w) ≫
            (G.map u).toFunctor.map ((f.app ⟨X.as⟩).toFunctor.map (eqToHom hfstX)) := by
            erw [CategoryTheory.Functor.comp_map]
        _ = (f.naturality u).hom.toNatTrans.app
              (((ofPresheafHom (a ≫ R.toSource)).app X).toFunctor.obj w) ≫
            eqToHom (congrArg (G.map u).toFunctor.obj
              (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)) := by
            erw [eqToHom_map, eqToHom_map]
    have htnat : eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj
          (congrArg ((schemeStack T).toSchPseudofunctor.map u).toFunctor.obj hsndX)) ≫
        (t.naturality u).hom.toNatTrans.app OX.snd =
      (t.naturality u).hom.toNatTrans.app
          (((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).app X).toFunctor.obj w) ≫
        eqToHom (congrArg (G.map u).toFunctor.obj
          (congrArg (t.app ⟨X.as⟩).toFunctor.obj hsndX)) := by
      have h := (t.naturality u).hom.toNatTrans.naturality (eqToHom hsndX)
      calc eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj
              (congrArg ((schemeStack T).toSchPseudofunctor.map u).toFunctor.obj hsndX)) ≫
            (t.naturality u).hom.toNatTrans.app OX.snd
          = (t.app ⟨Y.as⟩).toFunctor.map
              (((schemeStack T).toSchPseudofunctor.map u).toFunctor.map (eqToHom hsndX)) ≫
            (t.naturality u).hom.toNatTrans.app OX.snd := by
            erw [eqToHom_map]
            exact congrArg _ hsndX
        _ = (((schemeStack T).toSchPseudofunctor.map u).toFunctor ⋙
              (t.app ⟨Y.as⟩).toFunctor).map (eqToHom hsndX) ≫
            (t.naturality u).hom.toNatTrans.app OX.snd := by
            erw [CategoryTheory.Functor.comp_map]
        _ = (t.naturality u).hom.toNatTrans.app
              (((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).app X).toFunctor.obj w) ≫
            ((t.app ⟨X.as⟩).toFunctor ⋙ (G.map u).toFunctor).map (eqToHom hsndX) := h
        _ = (t.naturality u).hom.toNatTrans.app
              (((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).app X).toFunctor.obj w) ≫
            (G.map u).toFunctor.map ((t.app ⟨X.as⟩).toFunctor.map (eqToHom hsndX)) := by
            erw [CategoryTheory.Functor.comp_map]
        _ = (t.naturality u).hom.toNatTrans.app
              (((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).app X).toFunctor.obj w) ≫
            eqToHom (congrArg (G.map u).toFunctor.obj
              (congrArg (t.app ⟨X.as⟩).toFunctor.obj hsndX)) := by
            erw [eqToHom_map, eqToHom_map]
    have hclaimf : eqToHom (congrArg (f.app ⟨Y.as⟩).toFunctor.obj
          (congrArg ((schemeStack U).toSchPseudofunctor.map u).toFunctor.obj hfstX)).symm ≫
        (f.naturality u).hom.toNatTrans.app
          (((ofPresheafHom (a ≫ R.toSource)).app X).toFunctor.obj w) =
      (f.naturality u).hom.toNatTrans.app OX.fst ≫
        eqToHom (congrArg (G.map u).toFunctor.obj
          (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)).symm := by
      have hc1 : eqToHom (congrArg (f.app ⟨Y.as⟩).toFunctor.obj
            (congrArg ((schemeStack U).toSchPseudofunctor.map u).toFunctor.obj hfstX)).symm ≫
          eqToHom (congrArg (f.app ⟨Y.as⟩).toFunctor.obj
            (congrArg ((schemeStack U).toSchPseudofunctor.map u).toFunctor.obj hfstX)) = 𝟙 _ := by
        erw [eqToHom_trans]; exact rfl
      have hc2 : eqToHom (congrArg (G.map u).toFunctor.obj
            (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)).symm ≫
          eqToHom (congrArg (G.map u).toFunctor.obj
            (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)) = 𝟙 _ := by
        erw [eqToHom_trans]; exact rfl
      apply (cancel_mono (eqToHom (congrArg (G.map u).toFunctor.obj
        (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)))).mp
      erw [Category.assoc, Category.assoc, ←hfnat, hc2, Category.comp_id,
        ←Category.assoc, hc1, Category.id_comp]
    have hclaimt : eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj
          (congrArg ((schemeStack T).toSchPseudofunctor.map u).toFunctor.obj hsndX)).symm ≫
        (t.naturality u).hom.toNatTrans.app
          (((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).app X).toFunctor.obj w) =
      (t.naturality u).hom.toNatTrans.app OX.snd ≫
        eqToHom (congrArg (G.map u).toFunctor.obj
          (congrArg (t.app ⟨X.as⟩).toFunctor.obj hsndX)).symm := by
      have hc1 : eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj
            (congrArg ((schemeStack T).toSchPseudofunctor.map u).toFunctor.obj hsndX)).symm ≫
          eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj
            (congrArg ((schemeStack T).toSchPseudofunctor.map u).toFunctor.obj hsndX)) = 𝟙 _ := by
        erw [eqToHom_trans]; exact rfl
      have hc2 : eqToHom (congrArg (G.map u).toFunctor.obj
            (congrArg (t.app ⟨X.as⟩).toFunctor.obj hsndX)).symm ≫
          eqToHom (congrArg (G.map u).toFunctor.obj
            (congrArg (t.app ⟨X.as⟩).toFunctor.obj hsndX)) = 𝟙 _ := by
        erw [eqToHom_trans]; exact rfl
      apply (cancel_mono (eqToHom (congrArg (G.map u).toFunctor.obj
        (congrArg (t.app ⟨X.as⟩).toFunctor.obj hsndX)))).mp
      erw [Category.assoc, Category.assoc, ←htnat, hc2, Category.comp_id,
        ←Category.assoc, hc1, Category.id_comp]
    have hidY : eqToHom (congrArg (f.app ⟨Y.as⟩).toFunctor.obj hfstY) = 𝟙 _ := by
      exact rfl
    have hidX : (G.map u).toFunctor.map
        (eqToHom (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)) = 𝟙 _ := by
      erw [eqToHom_map]; exact rfl
    have hidXs : eqToHom (congrArg (G.map u).toFunctor.obj
        (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)).symm = 𝟙 _ := by
      exact rfl
    have hcancel : ∀ {C : Type (u + 1)} [Category.{u} C] {A B : C} (p : A = B),
        eqToHom p.symm ≫ eqToHom p = 𝟙 B := by
      intro C _ A B p
      erw [eqToHom_trans]; exact rfl
    have hcancelA : ∀ {C : Type (u + 1)} [Category.{u} C] {A B D : C} (p : A = B) (g : B ⟶ D),
        eqToHom p.symm ≫ eqToHom p ≫ g = g := by
      intro C _ A B D p g
      erw [←Category.assoc, eqToHom_trans]
      simp only [show eqToHom (p.symm.trans p) = 𝟙 B from rfl, Category.id_comp]
    have step1 : (eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj hsndY) ≫ OY.iso.inv ≫
            eqToHom (congrArg (f.app ⟨Y.as⟩).toFunctor.obj hfstY)) ≫
          (f.app ⟨Y.as⟩).toFunctor.map
            (((ofPresheafHom (a ≫ R.toSource)).naturality u).hom.toNatTrans.app w) ≫
        (f.naturality u).hom.toNatTrans.app
          (((ofPresheafHom (a ≫ R.toSource)).app X).toFunctor.obj w)
      = eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj hsndY) ≫ OY.iso.inv ≫
          (f.app ⟨Y.as⟩).toFunctor.map η.hom.fst ≫
          eqToHom (congrArg (f.app ⟨Y.as⟩).toFunctor.obj
            (congrArg ((schemeStack U).toSchPseudofunctor.map u).toFunctor.obj hfstX)).symm ≫
          (f.naturality u).hom.toNatTrans.app
            (((ofPresheafHom (a ≫ R.toSource)).app X).toFunctor.obj w) := by
      erw [hfη']
      erw [Category.assoc, Category.assoc, hidY, Category.id_comp, Category.id_comp, Category.assoc]
      exact rfl
    have step2 : eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj hsndY) ≫ OY.iso.inv ≫
          (f.app ⟨Y.as⟩).toFunctor.map η.hom.fst ≫
          eqToHom (congrArg (f.app ⟨Y.as⟩).toFunctor.obj
            (congrArg ((schemeStack U).toSchPseudofunctor.map u).toFunctor.obj hfstX)).symm ≫
          (f.naturality u).hom.toNatTrans.app
            (((ofPresheafHom (a ≫ R.toSource)).app X).toFunctor.obj w)
      = eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj hsndY) ≫
          ((OY.iso.inv ≫ (f.app ⟨Y.as⟩).toFunctor.map η.hom.fst ≫
            (f.naturality u).hom.toNatTrans.app OX.fst) ≫
            eqToHom (congrArg (G.map u).toFunctor.obj
              (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)).symm) := by
      erw [hclaimf]
      erw [Category.assoc, Category.assoc]
      exact rfl
    have step3 : eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj hsndY) ≫
          ((OY.iso.inv ≫ (f.app ⟨Y.as⟩).toFunctor.map η.hom.fst ≫
            (f.naturality u).hom.toNatTrans.app OX.fst) ≫
            eqToHom (congrArg (G.map u).toFunctor.obj
              (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)).symm)
      = eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj hsndY) ≫
          (((t.app ⟨Y.as⟩).toFunctor.map η.hom.snd ≫
            (t.naturality u).hom.toNatTrans.app OX.snd ≫
            (G.map u).toFunctor.map OX.iso.inv) ≫
            eqToHom (congrArg (G.map u).toFunctor.obj
              (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)).symm) :=
      by rw [hcore]
    have step4 : eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj hsndY) ≫
          (((t.app ⟨Y.as⟩).toFunctor.map η.hom.snd ≫
            (t.naturality u).hom.toNatTrans.app OX.snd ≫
            (G.map u).toFunctor.map OX.iso.inv) ≫
            eqToHom (congrArg (G.map u).toFunctor.obj
              (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)).symm)
      = eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj hsndY) ≫
          (t.app ⟨Y.as⟩).toFunctor.map η.hom.snd ≫
          (t.naturality u).hom.toNatTrans.app OX.snd ≫
          (G.map u).toFunctor.map OX.iso.inv ≫
          (G.map u).toFunctor.map (eqToHom (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)) := by
      erw [hidXs, hidX]
      repeat erw [Category.assoc]
      repeat erw [Category.comp_id]; exact rfl
    have step5 : eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj hsndY) ≫
          (t.app ⟨Y.as⟩).toFunctor.map η.hom.snd ≫
          (t.naturality u).hom.toNatTrans.app OX.snd ≫
          (G.map u).toFunctor.map OX.iso.inv ≫
          (G.map u).toFunctor.map (eqToHom (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX))
      = ((t.app ⟨Y.as⟩).toFunctor.map
            (((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).naturality u).hom.toNatTrans.app w) ≫
          (t.naturality u).hom.toNatTrans.app
            (((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).app X).toFunctor.obj w)) ≫
        (G.map u).toFunctor.map
          (eqToHom (congrArg (t.app ⟨X.as⟩).toFunctor.obj hsndX) ≫ OX.iso.inv ≫
            eqToHom (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)) := by
      erw [hgη']
      erw [Category.assoc, Category.assoc, Category.assoc]
      erw [←Category.assoc (f := eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj
            (congrArg ((schemeStack T).toSchPseudofunctor.map u).toFunctor.obj hsndX)).symm)
          (g := (t.naturality u).hom.toNatTrans.app
            (((ofPresheafHom (yoneda.map (yoneda.preimage (a ≫ R.toBase)))).app X).toFunctor.obj w))
          (h := (G.map u).toFunctor.map
            (eqToHom (congrArg (t.app ⟨X.as⟩).toFunctor.obj hsndX) ≫ OX.iso.inv ≫
              eqToHom (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)))]
      erw [hclaimt]
      erw [CategoryTheory.Functor.map_comp (self := (G.map u).toFunctor), CategoryTheory.Functor.map_comp (self := (G.map u).toFunctor)]
      erw [eqToHom_map (F := (G.map u).toFunctor)
        (p := congrArg (t.app ⟨X.as⟩).toFunctor.obj hsndX)]
      erw [Category.assoc]
      show eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj hsndY) ≫
            (t.app ⟨Y.as⟩).toFunctor.map η.hom.snd ≫
            (t.naturality u).hom.toNatTrans.app OX.snd ≫
            (G.map u).toFunctor.map OX.iso.inv ≫
            (G.map u).toFunctor.map (eqToHom (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX)) =
          eqToHom (congrArg (t.app ⟨Y.as⟩).toFunctor.obj hsndY) ≫
            (t.app ⟨Y.as⟩).toFunctor.map η.hom.snd ≫
            (t.naturality u).hom.toNatTrans.app OX.snd ≫
            eqToHom (congrArg (G.map u).toFunctor.obj
              (congrArg (t.app ⟨X.as⟩).toFunctor.obj hsndX)).symm ≫
            eqToHom (congrArg (G.map u).toFunctor.obj
              (congrArg (t.app ⟨X.as⟩).toFunctor.obj hsndX)) ≫
            (G.map u).toFunctor.map OX.iso.inv ≫
            (G.map u).toFunctor.map (eqToHom (congrArg (f.app ⟨X.as⟩).toFunctor.obj hfstX))
      conv_rhs => erw [hcancelA]
    exact step1.trans (step2.trans (step3.trans (step4.trans step5)))

end HodgeAtoms.Stack
