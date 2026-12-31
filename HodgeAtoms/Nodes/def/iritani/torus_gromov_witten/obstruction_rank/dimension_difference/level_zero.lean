module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- When an index type `I` is a singleton `{i₀}`, evaluating at `i₀` gives a bicategorical
equivalence between `relativeCechLevel I f t` and `TauCeti.Stack.twoFiberProduct f t`. -/
theorem relativeCechLevel_levelZero_equiv {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ G) (t : H ⟶ G) (I : Type) (i₀ : I) (hI : ∀ i : I, i = i₀) :
    ∃ e : Bicategory.Equivalence
        (relativeCechLevel.{u + 1, u, u, u + 1} I f t)
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t),
      ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (z : (relativeCechLevel.{u + 1, u, u, u + 1} I f t).obj W),
        (e.hom.app W).toFunctor.obj z =
          ⟨z.fst, z.snd i₀,
            ⟨z.iso.hom i₀, z.iso.inv i₀,
              congrFun z.iso.hom_inv_id i₀, congrFun z.iso.inv_hom_id i₀⟩⟩ := by
  let eval : relativeCechLevel.{u + 1, u, u, u + 1} I f t ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f t :=
    { app := fun W => Functor.toCatHom
        { obj := fun z =>
            ⟨z.fst, z.snd i₀,
              ⟨z.iso.hom i₀, z.iso.inv i₀,
                congrFun z.iso.hom_inv_id i₀, congrFun z.iso.inv_hom_id i₀⟩⟩
          map := fun m => ⟨m.fst, m.snd i₀, congrFun m.w i₀⟩
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      naturality := fun {W W'} v =>
        Cat.Hom.isoMk (NatIso.ofComponents (fun z =>
          let z' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).obj W :=
            ⟨z.fst, z.snd i₀,
              ⟨z.iso.hom i₀, z.iso.inv i₀,
                congrFun z.iso.hom_inv_id i₀, congrFun z.iso.inv_hom_id i₀⟩⟩
          CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            rcases W with ⟨W⟩
            rcases W' with ⟨W'⟩
            rcases v with ⟨v⟩
            have h1 := congrFun (twoFibreProduct_map_obj_iso_hom.{u, u + 1}
              (f ≫ relativeCechPowerDiagonal I G)
              (relativeCechPowerHom I t) v z) i₀
            have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f t v z'
            have hdiag : (((f ≫ relativeCechPowerDiagonal I G).naturality v.toLoc).hom.toNatTrans.app z.fst) i₀ =
                (f.naturality v.toLoc).hom.toNatTrans.app z.fst := by
              simp only [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
                relativeCechPowerDiagonal, Iso.refl_hom]
              change (f.naturality v.toLoc).hom.toNatTrans.app z.fst ≫ 𝟙 _ = _
              exact Category.comp_id _
            change (f.app ⟨W'⟩).toFunctor.map (𝟙 _) ≫
                (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).map v.toLoc).toFunctor.obj z').iso.hom =
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
                (f ≫ relativeCechPowerDiagonal I G)
                (relativeCechPowerHom I t)).map v.toLoc).toFunctor.obj z).iso.hom i₀ ≫
                (t.app ⟨W'⟩).toFunctor.map (𝟙 _)
            rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
            erw [Category.comp_id, h1, h2]
            change (f.naturality v.toLoc).hom.toNatTrans.app z.fst ≫
                (G.map v.toLoc).toFunctor.map (z.iso.hom i₀) ≫
                (t.naturality v.toLoc).inv.toNatTrans.app (z.snd i₀) =
              (((f ≫ relativeCechPowerDiagonal I G).naturality v.toLoc).hom.toNatTrans.app z.fst) i₀ ≫
                (G.map v.toLoc).toFunctor.map (z.iso.hom i₀) ≫
                (t.naturality v.toLoc).inv.toNatTrans.app (z.snd i₀)
            rw [hdiag]))
          (fun _ => by
            apply CategoricalPullback.hom_ext
            · exact (Category.comp_id _).trans (Category.id_comp _).symm
            · exact (Category.comp_id _).trans (Category.id_comp _).symm))
      naturality_naturality := fun {a b u v} η => by
        obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 u := Subsingleton.elim _ _
        rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
        ext z
        apply CategoricalPullback.hom_ext <;>
          · simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
              Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
              Cat.Hom₂.id_app, Functor.toCatHom_toFunctor, CategoryTheory.Functor.map_id]
            rfl
      naturality_id := fun a => by
        ext z
        apply CategoricalPullback.hom_ext
        · simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
            Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
            Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl,
            Functor.toCatHom_toFunctor, Category.comp_id]
          exact Category.id_comp _
        · simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
            Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
            Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl,
            Functor.toCatHom_toFunctor, Category.comp_id]
          have h_id : (((H.comp (catPower I)).mapId' (𝟙 a.as).toLoc rfl).hom.toNatTrans.app
              z.snd) i₀ = (H.mapId' (𝟙 a.as).toLoc rfl).hom.toNatTrans.app (z.snd i₀) := by
            simp only [Pseudofunctor.mapId', Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
              Pseudofunctor.comp_mapId, Cat.Hom₂.comp_app, catPower, Iso.refl_hom,
              Cat.Hom₂.id_app]
            change ((H.map₂ (eqToIso _).hom).toNatTrans.app (z.snd i₀)) ≫
                ((H.mapId _).hom.toNatTrans.app (z.snd i₀) ≫ 𝟙 _) =
              ((H.map₂ (eqToIso _).hom).toNatTrans.app (z.snd i₀)) ≫
                (H.mapId _).hom.toNatTrans.app (z.snd i₀)
            rw [Category.comp_id]
          exact (Category.id_comp _).trans h_id.symm
      naturality_comp := fun {a b c} u v => by
        ext z
        have hcomp_eq : ∀ {D : Type (u + 1)} [Category.{u, u + 1} D] {X Y : D}
            (m₁ m₂ : X ⟶ Y) (e₁ : X ⟶ X) (e₂ : Y ⟶ Y) (e₃ : Y ⟶ Y),
            m₁ = m₂ → e₁ = 𝟙 X → e₂ = 𝟙 Y → e₃ = 𝟙 Y → e₁ ≫ m₁ = m₂ ≫ (e₂ ≫ e₃) := by
          rintro _ _ _ _ m _ _ _ _ rfl rfl rfl rfl
          simp only [Category.id_comp, Category.comp_id]
        apply CategoricalPullback.hom_ext
        · simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
            Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
            Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl,
            Functor.toCatHom_toFunctor, Category.id_comp, Category.comp_id]
          refine hcomp_eq _ _ _ _ _ rfl rfl rfl ?_
          exact CategoryTheory.Functor.map_id (F.map v).toFunctor _
        · simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
            Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
            Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl,
            Functor.toCatHom_toFunctor, Category.id_comp, Category.comp_id]
          refine hcomp_eq _ _ _ _ _ ?_ rfl rfl ?_
          · have h_comp : (((H.comp (catPower I)).mapComp' u.as.toLoc v.as.toLoc
                (u.as ≫ v.as).toLoc rfl).hom.toNatTrans.app z.snd) i₀ =
                (H.mapComp' u.as.toLoc v.as.toLoc (u.as ≫ v.as).toLoc rfl).hom.toNatTrans.app
                  (z.snd i₀) := by
              simp only [Pseudofunctor.mapComp', Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
                Pseudofunctor.comp_mapComp, Cat.Hom₂.comp_app, catPower, Iso.refl_hom,
                Cat.Hom₂.id_app]
              change ((H.map₂ (eqToIso _).hom).toNatTrans.app (z.snd i₀)) ≫
                  ((H.mapComp _ _).hom.toNatTrans.app (z.snd i₀) ≫ 𝟙 _) =
                ((H.map₂ (eqToIso _).hom).toNatTrans.app (z.snd i₀)) ≫
                  (H.mapComp _ _).hom.toNatTrans.app (z.snd i₀)
              rw [Category.comp_id]
            exact h_comp.symm
          · exact CategoryTheory.Functor.map_id (H.map v).toFunctor _ }
  have heq : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ, (eval.app W).toFunctor.IsEquivalence := by
    intro W
    let invF : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).obj W ⥤
        (relativeCechLevel.{u + 1, u, u, u + 1} I f t).obj W :=
      { obj := fun w =>
          ⟨w.fst, fun _ => w.snd,
            ⟨fun _ => w.iso.hom, fun _ => w.iso.inv,
              by funext _; exact w.iso.hom_inv_id,
              by funext _; exact w.iso.inv_hom_id⟩⟩
        map := fun m => ⟨m.fst, fun _ => m.snd, by funext _; exact m.w⟩
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> [rfl; (funext _; rfl)]
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> [rfl; (funext _; rfl)] }
    refine Functor.IsEquivalence.mk' invF ?_ ?_
    · refine NatIso.ofComponents (fun z => CategoricalPullback.mkIso (Iso.refl _)
        (Pi.isoMk (fun i => eqToIso (congrArg z.snd (hI i)))) ?_) ?_
      · funext i
        have hi : i = i₀ := hI i
        subst hi
        change (f.app W).toFunctor.map (𝟙 z.fst) ≫ z.iso.hom i =
          z.iso.hom i ≫ (t.app W).toFunctor.map (eqToHom (congrArg z.snd (hI i)))
        have hself : eqToHom (congrArg z.snd (hI i)) = 𝟙 (z.snd i) := eqToHom_refl _ _
        rw [hself, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
        exact (Category.comp_id _).symm
      · intro z₁ z₂ m
        apply CategoricalPullback.hom_ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · funext i
          have hi : i = i₀ := hI i
          subst hi
          change m.snd i ≫ eqToHom (congrArg z₂.snd (hI i)) =
            eqToHom (congrArg z₁.snd (hI i)) ≫ m.snd i
          rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    · refine NatIso.ofComponents (fun w =>
        CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          change (f.app W).toFunctor.map (𝟙 _) ≫ w.iso.hom =
            w.iso.hom ≫ (t.app W).toFunctor.map (𝟙 _)
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id])) ?_
      intro w₁ w₂ m
      apply CategoricalPullback.hom_ext <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact ⟨@Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ eval heq,
    fun _ _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Level 0 of `representedSmoothCech X hX a` is isomorphic as a presheaf to `yoneda.obj a.U`,
sending a section `y` to the `0`-th atlas lift of `rep.inv y`. -/
theorem representedSmoothCech_levelZero_iso {X : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (a : SmoothAtlas X.toSchPseudofunctor)
    (n : SemiSimplexCategoryᵒᵖ) (hn : n.unop.len = 0) :
    let Y := (representedSmoothCech X hX a).obj n
    let rep := (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a n).1.2
    let i₀ : Fin (n.unop.len + 1) := ⟨0, by omega⟩
    ∃ e : Y.obj ≅ yoneda.obj a.U,
      ∀ (T : Scheme.{u}ᵒᵖ) (y : Y.obj.obj T),
        e.hom.app T y = (((rep.inv.app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩).snd i₀).down.as := by
  intro Y rep i₀
  have hI : ∀ i : Fin (n.unop.len + 1), i = i₀ := fun i => Fin.ext (by omega)
  obtain ⟨eEval, heEval⟩ := relativeCechLevel_levelZero_equiv (𝟙 X.toSchPseudofunctor) a.map
    (Fin (n.unop.len + 1)) i₀ hI
  let sndM := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (𝟙 X.toSchPseudofunctor) a.map
  have hSndEq : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ, (sndM.app W).toFunctor.IsEquivalence := by
    intro W
    let invS : (schemeStack a.U).toSchPseudofunctor.obj W ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (𝟙 X.toSchPseudofunctor) a.map).obj W :=
      { obj := fun v => ⟨(a.map.app W).toFunctor.obj v, v, Iso.refl _⟩
        map := fun m => ⟨(a.map.app W).toFunctor.map m, m, by
          change (a.map.app W).toFunctor.map m ≫ 𝟙 _ = 𝟙 _ ≫ (a.map.app W).toFunctor.map m
          rw [Category.comp_id, Category.id_comp]⟩
        map_id := fun v => by
          apply CategoricalPullback.hom_ext
          · exact (a.map.app W).toFunctor.map_id v
          · rfl
        map_comp := fun m₁ m₂ => by
          apply CategoricalPullback.hom_ext
          · exact (a.map.app W).toFunctor.map_comp m₁ m₂
          · rfl }
    refine Functor.IsEquivalence.mk' invS ?_ ?_
    · refine NatIso.ofComponents (fun w =>
        CategoricalPullback.mkIso w.iso (Iso.refl _) (by
          change w.iso.hom ≫ 𝟙 _ = w.iso.hom ≫ (a.map.app W).toFunctor.map (𝟙 _)
          rw [CategoryTheory.Functor.map_id])) ?_
      intro w₁ w₂ m
      apply CategoricalPullback.hom_ext
      · change m.fst ≫ w₂.iso.hom = w₁.iso.hom ≫ (a.map.app W).toFunctor.map m.snd
        exact m.w
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  let eSnd : Bicategory.Equivalence
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (𝟙 X.toSchPseudofunctor) a.map)
      (schemeStack a.U).toSchPseudofunctor :=
    @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ sndM hSndEq
  let eqY : Bicategory.Equivalence
      (Pseudofunctor.ofPresheaf.{u + 1} Y.obj)
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj a.U)) :=
    rep.symm.trans (eEval.trans eSnd)
  let homY : Y.obj ⟶ yoneda.obj a.U := homOfStrongTrans eqY.hom
  let invY : yoneda.obj a.U ⟶ Y.obj := homOfStrongTrans eqY.inv
  have hhi : homY ≫ invY = 𝟙 Y.obj := by
    rw [← homOfStrongTrans_functorial.2.1, homOfStrongTrans_functorial.2.2 eqY.unit.symm,
      homOfStrongTrans_functorial.1]
  have hih : invY ≫ homY = 𝟙 (yoneda.obj a.U) := by
    rw [← homOfStrongTrans_functorial.2.1, homOfStrongTrans_functorial.2.2 eqY.counit,
      homOfStrongTrans_functorial.1]
  refine ⟨⟨homY, invY, hhi, hih⟩, fun T y => ?_⟩
  change (homOfStrongTrans eqY.hom).app T y = _
  rw [homOfStrongTrans_app]
  have h1 : (eqY.hom.app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩ =
      ((eEval.hom.app ⟨T⟩).toFunctor.obj ((rep.inv.app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩)).snd := rfl
  rw [h1, heEval ⟨T⟩ ((rep.inv.app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩)]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At level 0, `smoothAtlasCechMap` corresponds to `yoneda.map k` under the level-0
isomorphisms to the atlas schemes. -/
theorem smoothAtlasCechMap_levelZero_comm {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (n : SemiSimplexCategoryᵒᵖ) (hn : n.unop.len = 0)
    (eY : ((representedSmoothCech B hB aB).obj n).obj ≅ yoneda.obj aB.U)
    (heY : ∀ (T : Scheme.{u}ᵒᵖ) (y : ((representedSmoothCech B hB aB).obj n).obj.obj T),
      eY.hom.app T y =
        ((((relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
          (stackIdentity_isRepresentable B) aB n).1.2.inv.app ⟨T⟩).toFunctor.obj
            ⟨⟨y⟩⟩).snd ⟨0, by omega⟩).down.as)
    (eZ : ((representedSmoothCech S hS aS).obj n).obj ≅ yoneda.obj aS.U)
    (heZ : ∀ (T : Scheme.{u}ᵒᵖ) (z : ((representedSmoothCech S hS aS).obj n).obj.obj T),
      eZ.hom.app T z =
        ((((relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) aS n).1.2.inv.app ⟨T⟩).toFunctor.obj
            ⟨⟨z⟩⟩).snd ⟨0, by omega⟩).down.as) :
    ((smoothAtlasCechMap h hB hS aS aB k comm).app n).hom ≫ eZ.hom =
      eY.hom ≫ yoneda.map k := by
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
  ext T y
  change eZ.hom.app T (((smoothAtlasCechMap h hB hS aS aB k comm).app n).hom.app T y) =
    eY.hom.app T y ≫ k
  rw [heZ, heY]
  have hsrc := ((relativeCechSquareHasPoints_iff.mp hpts) n T).1
  have hsrc' := relativeCechSquareSourceHasPointsAtForStacks_iff.mp hsrc
  obtain ⟨iso⟩ := hsrc' y
  let i₀ : Fin (n.unop.len + 1) := ⟨0, by omega⟩
  have heq : (((repS.inv.app ⟨T⟩).toFunctor.obj
        ⟨⟨((smoothAtlasCechMap h hB hS aS aB k comm).app n).hom.app T y⟩⟩).snd i₀).down.as =
      ((relativeCechSquarePoint.{u + 1, u, u, u + 1} commId comm
        (Fin (n.unop.len + 1)) ⟨T⟩
        ((repB.inv.app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩)).snd i₀).down.as :=
    Discrete.eq_of_hom (iso.hom.snd i₀)
  rw [heq, relativeCechSquarePoint_eq]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At level 0, any strong transformation `q` from the represented Čech space to
`relativeCechLevel I h aS.map` matching `relativeCechSquarePoint` pointwise corresponds, under
`eY` and `eQ`, to the smooth atlas lift `r`. -/
theorem smoothAtlasCechQ_levelZero_iso_lift {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack h aS.map))
    (eB : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aS.map ≅ aB.map)
    (eS : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h aS.map ≅ SchemeMap k)
    (hcomm : smoothAtlasLiftCell h aS aB k r eB eS = comm)
    (n : SemiSimplexCategoryᵒᵖ) (hn : n.unop.len = 0)
    (eY : ((representedSmoothCech B hB aB).obj n).obj ≅ yoneda.obj aB.U)
    (heY : ∀ (T : Scheme.{u}ᵒᵖ) (y : ((representedSmoothCech B hB aB).obj n).obj.obj T),
      eY.hom.app T y =
        ((((relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
          (stackIdentity_isRepresentable B) aB n).1.2.inv.app ⟨T⟩).toFunctor.obj
            ⟨⟨y⟩⟩).snd ⟨0, by omega⟩).down.as)
    (eQ : Bicategory.Equivalence
      (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) h aS.map)
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} h aS.map))
    (heQ : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) h aS.map).obj W),
      (eQ.hom.app W).toFunctor.obj z =
        ⟨z.fst, z.snd ⟨0, by omega⟩,
          ⟨z.iso.hom ⟨0, by omega⟩, z.iso.inv ⟨0, by omega⟩,
            congrFun z.iso.hom_inv_id ⟨0, by omega⟩,
            congrFun z.iso.inv_hom_id ⟨0, by omega⟩⟩⟩)
    (q : Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj n).obj ⟶
      relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) h aS.map)
    (hq : ∀ (X : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (Pseudofunctor.ofPresheaf.{u + 1} ((representedSmoothCech B hB aB).obj n).obj).obj X),
      Nonempty ((q.app X).toFunctor.obj x ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} (f := h) (f' := 𝟙 B.toSchPseudofunctor)
          (h := h) (h' := 𝟙 B.toSchPseudofunctor) (t := aS.map) (t' := aB.map)
          (b := SchemeMap k) (Iso.refl _) comm (Fin (n.unop.len + 1)) X
          (((relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
            (stackIdentity_isRepresentable B) aB n).1.2.inv.app X).toFunctor.obj x))) :
    Nonempty ((HodgeAtoms.Stack.ofPresheafHom eY.inv ≫ q ≫ eQ.hom :
      (schemeStack aB.U).toSchPseudofunctor ⟶ (twoFibreProductStack h aS.map).toSchPseudofunctor) ≅
      r) := by
  let i₀ : Fin (n.unop.len + 1) := ⟨0, by omega⟩
  let W : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op aB.U⟩
  let idU : (schemeStack aB.U).toSchPseudofunctor.obj W := ⟨⟨𝟙 aB.U⟩⟩
  let y₀ : ((representedSmoothCech B hB aB).obj n).obj.obj (op aB.U) :=
    eY.inv.app (op aB.U) (𝟙 aB.U)
  let repB := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB n).1.2
  let z₀ := (repB.inv.app W).toFunctor.obj ⟨⟨y₀⟩⟩
  have hz₀_snd : z₀.snd i₀ = idU := by
    have h1 := heY (op aB.U) y₀
    have h2 : eY.hom.app (op aB.U) y₀ = 𝟙 aB.U := by
      change (eY.inv ≫ eY.hom).app (op aB.U) (𝟙 aB.U) = 𝟙 aB.U
      rw [eY.inv_hom_id]
      rfl
    have h3 : (z₀.snd i₀).down.as = 𝟙 aB.U := h1.symm.trans h2
    apply ULift.ext
    apply Discrete.ext
    exact h3
  obtain ⟨iso_q⟩ := hq W ⟨⟨y₀⟩⟩
  let iso1 : ((HodgeAtoms.Stack.ofPresheafHom eY.inv ≫ q ≫ eQ.hom).app W).toFunctor.obj idU ≅
      (eQ.hom.app W).toFunctor.obj
        (relativeCechSquarePoint.{u + 1, u, u, u + 1} (f := h) (f' := 𝟙 B.toSchPseudofunctor)
          (h := h) (h' := 𝟙 B.toSchPseudofunctor) (t := aS.map) (t' := aB.map)
          (b := SchemeMap k) (Iso.refl _) comm (Fin (n.unop.len + 1)) W z₀) :=
    (eQ.hom.app W).toFunctor.mapIso iso_q
  let mid : (twoFibreProductStack h aS.map).toSchPseudofunctor.obj W :=
    ⟨(aB.map.app W).toFunctor.obj idU,
      ((SchemeMap k).app W).toFunctor.obj idU,
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app idU).symm⟩
  let iso2 : (eQ.hom.app W).toFunctor.obj
        (relativeCechSquarePoint.{u + 1, u, u, u + 1} (f := h) (f' := 𝟙 B.toSchPseudofunctor)
          (h := h) (h' := 𝟙 B.toSchPseudofunctor) (t := aS.map) (t' := aB.map)
          (b := SchemeMap k) (Iso.refl _) comm (Fin (n.unop.len + 1)) W z₀) ≅ mid := by
    rw [heQ, relativeCechSquarePoint_eq]
    let zIso : z₀.fst ≅ (aB.map.app W).toFunctor.obj (z₀.snd i₀) :=
      ⟨z₀.iso.hom i₀, z₀.iso.inv i₀,
        congrFun z₀.iso.hom_inv_id i₀, congrFun z₀.iso.inv_hom_id i₀⟩
    let fstIso : z₀.fst ≅ (aB.map.app W).toFunctor.obj idU :=
      zIso ≪≫ eqToIso (congrArg (aB.map.app W).toFunctor.obj hz₀_snd)
    let sndIso : ((SchemeMap k).app W).toFunctor.obj (z₀.snd i₀) ≅
        ((SchemeMap k).app W).toFunctor.obj idU :=
      eqToIso (congrArg ((SchemeMap k).app W).toFunctor.obj hz₀_snd)
    refine CategoricalPullback.mkIso fstIso sndIso ?_
    change (h.app W).toFunctor.map fstIso.hom ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app idU).inv =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (Iso.refl (𝟙 B.toSchPseudofunctor ≫ h)) W)).app z₀.fst).hom ≫
        (h.app W).toFunctor.map (z₀.iso.hom i₀) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app (z₀.snd i₀)).inv) ≫
        (aS.map.app W).toFunctor.map sndIso.hom
    have hrefl : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (Iso.refl (𝟙 B.toSchPseudofunctor ≫ h)) W)).app z₀.fst).hom = 𝟙 _ := by
      simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    rw [hrefl, Category.id_comp]
    have hEqGen : ∀ (v : (schemeStack aB.U).toSchPseudofunctor.obj W) (hv : z₀.snd i₀ = v),
        (h.app W).toFunctor.map (zIso.hom ≫ (eqToIso (congrArg (aB.map.app W).toFunctor.obj hv)).hom) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app v).inv =
        ((h.app W).toFunctor.map (z₀.iso.hom i₀) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app (z₀.snd i₀)).inv) ≫
          (aS.map.app W).toFunctor.map
            (eqToIso (congrArg ((SchemeMap k).app W).toFunctor.obj hv)).hom := by
      rintro _ rfl
      change (h.app W).toFunctor.map (z₀.iso.hom i₀ ≫ 𝟙 _) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app (z₀.snd i₀)).inv =
        ((h.app W).toFunctor.map (z₀.iso.hom i₀) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app (z₀.snd i₀)).inv) ≫
          (aS.map.app W).toFunctor.map (𝟙 _)
      rw [Category.comp_id, CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
    exact hEqGen idU hz₀_snd
  let eB_id : ((r.app W).toFunctor.obj idU).fst ≅ (aB.map.app W).toFunctor.obj idU :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB W)).app idU
  let eS_id : ((r.app W).toFunctor.obj idU).snd ≅ ((SchemeMap k).app W).toFunctor.obj idU :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eS W)).app idU
  let iso3 : (r.app W).toFunctor.obj idU ≅ mid :=
    CategoricalPullback.mkIso eB_id eS_id (by
      have heB : eB_id.inv = (eB.inv.as.app W).toNatTrans.app idU := by
        simp only [eB_id, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      have heS : eS_id.hom = (eS.hom.as.app W).toNatTrans.app idU := by
        simp only [eS_id, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      have hci : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app idU).inv =
          (h.app W).toFunctor.map eB_id.inv ≫
            ((r.app W).toFunctor.obj idU).iso.hom ≫
            (aS.map.app W).toFunctor.map eS_id.hom := by
        have h1 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app idU).inv =
            (comm.inv.as.app W).toNatTrans.app idU := by
          simp only [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        rw [h1, ← hcomm, heB, heS]
        exact smoothAtlasLiftCell_inv_app h aS aB k r eB eS W idU
      change (h.app W).toFunctor.map eB_id.hom ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app idU).inv =
        ((r.app W).toFunctor.obj idU).iso.hom ≫ (aS.map.app W).toFunctor.map eS_id.hom
      rw [hci, ← Category.assoc, ← CategoryTheory.Functor.map_comp, eB_id.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp])
  exact ⟨strongTrans_iso_of_schemeStack_id _ r (iso1 ≪≫ iso2 ≪≫ iso3.symm)⟩

end HodgeAtoms.Stack
