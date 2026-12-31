module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pasting of 2-fibre products: given a scheme representation `S` of `W₂ ×_X h_V` over `V` along
`v ≫ f₁ : h_V → X`, the induced morphism `s : h_S → W₁ ×_X W₂` forms a 2-cartesian square with
`h_q : h_S → h_V`, the first projection `W₁ ×_X W₂ → W₁`, and `v : h_V → W₁`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_presentation_base_change"]
theorem glue_wellNighAffine_coarseSpaces_relationChartPresentation_baseChange
    (X W₁ W₂ : StackInGroupoids.{u})
    (f₁ : StackInGroupoids.Hom W₁ X) (f₂ : StackInGroupoids.Hom W₂ X)
    (V : Scheme.{u}) (v : StackInGroupoids.Hom (schemeStack V) W₁)
    (R : SpaceRep f₂ (v.vcomp f₁))
    (S : Scheme.{u}) (e : yoneda.obj S ≅ R.space) (q : S ⟶ V)
    (hq : e.hom ≫ R.toBase = yoneda.map q) :
    ∃ s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f₁ f₂),
      HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) s
        (ofPresheafHom (yoneda.map q)) (TauCeti.Stack.twoFiberProduct.fst f₁ f₂) v := by
  classical
  -- Identity composition for strong transformations (used in the pasting step below).
  have hid : ∀ {F G : SchPseudofunctor.{u}} (η : F ⟶ G),
      (Pseudofunctor.StrongTrans.id F).vcomp η = η := by
    intro F G η
    have hnat : ∀ {a b} (f : a ⟶ b) (x : F.obj a),
        (((Pseudofunctor.StrongTrans.id F).vcomp η).naturality f).hom.toNatTrans.app x =
          (η.naturality f).hom.toNatTrans.app x := by
      intro a b f x
      show ((((Pseudofunctor.StrongTrans.id F : F ⟶ F) ≫ η).naturality f).hom.toNatTrans.app x) =
        (η.naturality f).hom.toNatTrans.app x
      have hidnat : ((Pseudofunctor.StrongTrans.id F).naturality f).hom.toNatTrans.app x =
          𝟙 (((F.map f).toFunctor).obj x) := by
        show (((ρ_ (F.map f)) ≪≫ (λ_ (F.map f)).symm).hom.toNatTrans.app x) =
          𝟙 (((F.map f).toFunctor).obj x)
        simp
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, hidnat]
      change (η.app b).toFunctor.map (𝟙 (((F.map f).toFunctor).obj x)) ≫
          (η.naturality f).hom.toNatTrans.app x =
        (η.naturality f).hom.toNatTrans.app x
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
    obtain ⟨app, nat, hn, hi, hc⟩ := η
    change (⟨((Pseudofunctor.StrongTrans.id F).vcomp ⟨app, nat, hn, hi, hc⟩).app,
      ((Pseudofunctor.StrongTrans.id F).vcomp ⟨app, nat, hn, hi, hc⟩).naturality,
      ((Pseudofunctor.StrongTrans.id F).vcomp ⟨app, nat, hn, hi, hc⟩).naturality_naturality,
      ((Pseudofunctor.StrongTrans.id F).vcomp ⟨app, nat, hn, hi, hc⟩).naturality_id,
      ((Pseudofunctor.StrongTrans.id F).vcomp ⟨app, nat, hn, hi, hc⟩).naturality_comp⟩ :
        Pseudofunctor.StrongTrans F G) = ⟨app, nat, hn, hi, hc⟩
    congr 1
    funext a b f
    apply Iso.ext
    ext x
    exact hnat f x
  -- The strong transformation from the discrete pseudofunctor of `R.space` to the
  -- 2-fibre product `W₂ ×_X h_V` given by `R.equiv`, with naturality `R.naturality`.
  -- Coherence holds because the fibres of the target have at most one morphism
  -- (`SpaceRep.subsingleton_hom`).
  let Φ : Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f₂ (v.vcomp f₁) :=
    { app X := (R.equiv X.as).toCatHom
      naturality f := Cat.Hom.isoMk (R.naturality f.as)
      naturality_naturality η := by
        obtain rfl := LocallyDiscrete.eq_of_hom η
        obtain rfl := Subsingleton.elim η (𝟙 _)
        rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
        exact Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id _ _ _ _ _
      naturality_id X := by
        ext k
        exact (R.subsingleton_hom X.as _ _).elim _ _
      naturality_comp f g := by
        ext k
        exact (R.subsingleton_hom _ _ _).elim _ _ }
  -- The second projection of `Φ` is the projection `R.toBase` of the representation:
  -- the fibre functors agree on objects, and the codomain has discrete fibres.
  haveI hdisc : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ,
      IsDiscrete (((schemeStack V).toSchPseudofunctor).obj T) :=
    fun T => inferInstanceAs (IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj V)).obj T))
  let isoSnd : @Iso (Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
        (schemeStack V).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (Φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁)))
      (ofPresheafHom R.toBase :
        Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ (schemeStack V).toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun X => Cat.Hom.isoMk (show
        (((Φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁))).app X).toFunctor ≅
          (((ofPresheafHom R.toBase :
            Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
              (schemeStack V).toSchPseudofunctor)).app X).toFunctor) from
        NatIso.ofComponents
          (fun k => Pseudofunctor.ofPresheaf.isoMk (by
            obtain ⟨⟨x⟩⟩ := k
            exact (R.toBase_app X.as x).symm))
          (fun _ => Subsingleton.elim _ _)))
      (fun _ => by ext k; exact Subsingleton.elim _ _)
  have eqSnd : Φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁)) =
      (ofPresheafHom R.toBase :
        Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ (schemeStack V).toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete isoSnd
  -- The induced map `h_S → W₂ ×_X h_V`.
  let mA : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f₂ (v.vcomp f₁)) :=
    (ofPresheafHom e.hom).vcomp Φ
  -- Its composite with the second projection is `h_q`, by `hq`.
  have eqmASnd : mA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁)) =
      (ofPresheafHom (yoneda.map q) :
        Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S) ⟶
          (schemeStack V).toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      ((Pseudofunctor.StrongTrans.associator (ofPresheafHom e.hom) Φ
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁))) ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom e.hom)
          (eqToIso eqSnd) ≪≫
        (Pseudofunctor.ofPresheafMapComp e.hom R.toBase).symm ≪≫
        eqToIso (congrArg Pseudofunctor.ofPresheafMap hq))
  -- The apex square: `h_S → W₂ ×_X h_V` over the second projection and the identity.
  have hapex : IsTwoCartesian (C := schemeStack V) mA (ofPresheafHom (yoneda.map q))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁))
      (Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor) := by
    refine ⟨{ isGroupoidValued_source := (twoFibreProductStack f₂ (v.vcomp f₁)).isGroupoid
              isGroupoidValued_target := (schemeStack V).isGroupoid
              isGroupoidValued_base := (schemeStack V).isGroupoid
              apex := (schemeStack S).toSchPseudofunctor
              fst := mA
              snd := ofPresheafHom (yoneda.map q)
              comm := eqToIso eqmASnd ≪≫ (ρ_ (ofPresheafHom (yoneda.map q))).symm
              isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
    haveI hid2 : (((Pseudofunctor.StrongTrans.id
        (schemeStack V).toSchPseudofunctor).app ⟨b⟩).toFunctor).IsEquivalence := by
      change (CategoryTheory.Functor.id
        ((schemeStack V).toSchPseudofunctor.obj ⟨b⟩)).IsEquivalence
      infer_instance
    haveI hΦ : (Φ.app ⟨b⟩).toFunctor.IsEquivalence := by
      haveI := R.isEquivalence b
      exact inferInstanceAs (R.equiv b).IsEquivalence
    have hinj : Function.Injective (e.hom.app b) := by
      intro x y h
      have h2 := congrArg (e.inv.app b) h
      simpa using h2
    haveI hE : ((ofPresheafHom e.hom).app ⟨b⟩).toFunctor.IsEquivalence := by
      constructor
      · exact ⟨fun _ => Discrete.hom_eq⟩
      · exact (Pseudofunctor.full_ofPresheafMap_app_iff e.hom ⟨b⟩).2 hinj
      · refine ⟨fun z => ?_⟩
        obtain ⟨⟨y⟩⟩ := z
        refine ⟨⟨⟨e.inv.app b y⟩⟩, ⟨Pseudofunctor.ofPresheaf.isoMk (by
          show e.hom.app b (e.inv.app b y) = y
          simp)⟩⟩
    have hmA : (mA.app ⟨b⟩).toFunctor.IsEquivalence := by
      have heq : (mA.app ⟨b⟩).toFunctor =
          ((ofPresheafHom e.hom).app ⟨b⟩).toFunctor ⋙ (Φ.app ⟨b⟩).toFunctor :=
        rfl
      rw [heq]
      exact @CategoryTheory.Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hE hΦ
    refine @CategoryTheory.Functor.isEquivalence_of_comp_right _ _ _ _ _ _ _
      (CategoryTheory.Limits.CategoricalPullback.π₁
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁)).app ⟨b⟩).toFunctor
        (((Pseudofunctor.StrongTrans.id
          (schemeStack V).toSchPseudofunctor).app ⟨b⟩).toFunctor)) ?_ ?_
    · exact CategoryTheory.Limits.CategoricalPullback.isEquivalence_π₁ _ _
    · change ((mA.app ⟨b⟩).toFunctor).IsEquivalence
      exact hmA
  -- The pasting map `W₂ ×_X h_V → W₁ ×_X W₂`, `(y₂, g, ε) ↦ (v g, y₂, ε⁻¹)`.
  let aTop : TauCeti.Stack.twoFiberProduct.{u + 1, u} f₂ (v.vcomp f₁) ⟶
      W₁.toSchPseudofunctor :=
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁)).vcomp v
  let bTop : TauCeti.Stack.twoFiberProduct.{u + 1, u} f₂ (v.vcomp f₁) ⟶
      W₂.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f₂ (v.vcomp f₁)
  let eTop : @Iso (TauCeti.Stack.twoFiberProduct.{u + 1, u} f₂ (v.vcomp f₁) ⟶
        X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (aTop.vcomp f₁) (bTop.vcomp f₂) :=
    (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁)) v f₁) ≪≫
      (TauCeti.Stack.twoFiberProduct.iso f₂ (v.vcomp f₁)).symm
  let top : StackInGroupoids.Hom (twoFibreProductStack f₂ (v.vcomp f₁))
      (twoFibreProductStack f₁ f₂) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f₁ f₂ aTop bTop eTop
  let commTop : @Iso (TauCeti.Stack.twoFiberProduct.{u + 1, u} f₂ (v.vcomp f₁) ⟶
        W₁.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (top.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f₁ f₂)) aTop :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f₁ f₂ aTop bTop eTop
  -- The pasting square is 2-Cartesian: its comparison functor is the pasting
  -- equivalence of categorical pullbacks.
  have hcart : IsTwoCartesian top
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁))
      (TauCeti.Stack.twoFiberProduct.fst f₁ f₂) v := by
    refine ⟨{ isGroupoidValued_source := (twoFibreProductStack f₁ f₂).isGroupoid
              isGroupoidValued_target := W₁.isGroupoid
              isGroupoidValued_base := (schemeStack V).isGroupoid
              apex := (twoFibreProductStack f₂ (v.vcomp f₁)).toSchPseudofunctor
              fst := top
              snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁)
              comm := commTop
              isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
    have hiso : ∀ y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f₂ (v.vcomp f₁)).obj ⟨b⟩,
        ((top.app ⟨b⟩).toFunctor.obj y).iso.hom = y.iso.inv := by
      intro y
      show (eTop.hom.as.app ⟨b⟩).toNatTrans.app y = y.iso.inv
      have hassoc : ((α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁))
          v f₁).hom.as.app ⟨b⟩).toNatTrans.app y = 𝟙 _ := by
        change (Bicategory.associator
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁)).app ⟨b⟩)
          (v.app ⟨b⟩) (f₁.app ⟨b⟩)).hom.toNatTrans.app y = _
        exact Cat.associator_hom_app _ _ _ y
      show (((α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f₂ (v.vcomp f₁)) v f₁) ≪≫
          (TauCeti.Stack.twoFiberProduct.iso f₂ (v.vcomp f₁)).symm).hom.as.app ⟨b⟩).toNatTrans.app y =
        y.iso.inv
      simp only [Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Cat.Hom₂.comp_app, hassoc, Iso.symm_hom,
        TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app]
      exact Category.id_comp _
    have hcomm : ∀ y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f₂ (v.vcomp f₁)).obj ⟨b⟩,
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commTop ⟨b⟩)).hom.app y =
          𝟙 ((top.app ⟨b⟩).toFunctor.obj y).fst := by
      intro y
      erw [CategoryTheory.Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      show ((Iso.refl (aTop.app ⟨b⟩)).hom.toNatTrans.app y) = _
      simp only [Iso.refl_hom]
      rfl
    constructor
    · refine ⟨fun {p q} φ ψ h => ?_⟩
      have h2 : φ.snd = ψ.snd := congrArg (fun θ => θ.snd) h
      have h1 : φ.fst = ψ.fst := congrArg (fun θ => θ.fst.snd) h
      exact CategoryTheory.Limits.CategoricalPullback.hom_ext h1 h2
    · refine ⟨fun {p q} ψ => ?_⟩
      have hw : ψ.fst.fst = (v.app ⟨b⟩).toFunctor.map ψ.snd := by
        have h : (CategoryTheory.Limits.CategoricalPullback.π₁
              (f₁.app ⟨b⟩).toFunctor (f₂.app ⟨b⟩).toFunctor).map ψ.fst ≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commTop ⟨b⟩)).hom.app q =
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commTop ⟨b⟩)).hom.app p ≫
              (v.app ⟨b⟩).toFunctor.map ψ.snd := ψ.w
        rw [hcomm p, hcomm q] at h
        exact (CategoryTheory.Category.comp_id _).symm.trans
          (h.trans (CategoryTheory.Category.id_comp _))
      refine ⟨⟨ψ.fst.snd, ψ.snd, ?_⟩, ?_⟩
      · have hfst : (f₁.app ⟨b⟩).toFunctor.map ψ.fst.fst ≫
            ((top.app ⟨b⟩).toFunctor.obj q).iso.hom =
            ((top.app ⟨b⟩).toFunctor.obj p).iso.hom ≫
              (f₂.app ⟨b⟩).toFunctor.map ψ.fst.snd := ψ.fst.w
        rw [hiso p, hiso q, hw] at hfst
        change (f₂.app ⟨b⟩).toFunctor.map ψ.fst.snd ≫ q.iso.hom =
          p.iso.hom ≫ (f₁.app ⟨b⟩).toFunctor.map ((v.app ⟨b⟩).toFunctor.map ψ.snd)
        refine (cancel_mono q.iso.inv).mp ?_
        erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, hfst,
          ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        rfl
      · apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · exact hw.symm
          · rfl
        · rfl
    · refine ⟨fun z => ?_⟩
      obtain ⟨⟨y1, y2, φw⟩, g, α⟩ := z
      refine ⟨⟨y2, g, φw.symm ≪≫ (f₁.app ⟨b⟩).toFunctor.mapIso α⟩, ⟨?_⟩⟩
      exact CategoryTheory.Limits.CategoricalPullback.mkIso
        (CategoryTheory.Limits.CategoricalPullback.mkIso α.symm (Iso.refl _) (by
          change (f₁.app ⟨b⟩).toFunctor.map α.symm.hom ≫ φw.hom =
            ((top.app ⟨b⟩).toFunctor.obj
              ⟨y2, g, φw.symm ≪≫ (f₁.app ⟨b⟩).toFunctor.mapIso α⟩).iso.hom ≫
              (f₂.app ⟨b⟩).toFunctor.map (𝟙 y2)
          rw [hiso ⟨y2, g, φw.symm ≪≫ (f₁.app ⟨b⟩).toFunctor.mapIso α⟩]
          erw [Iso.symm_hom, Iso.trans_inv, CategoryTheory.Functor.mapIso_inv, Iso.symm_inv,
            CategoryTheory.Functor.map_id, Category.comp_id]
          rfl))
        (Iso.refl _)
        (by
          show α.symm.hom ≫ α.hom =
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commTop ⟨b⟩)).app
              ⟨y2, g, φw.symm ≪≫ (f₁.app ⟨b⟩).toFunctor.mapIso α⟩).hom ≫
              (v.app ⟨b⟩).toFunctor.map (Iso.refl _).hom
          have h2 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commTop ⟨b⟩)).app
                ⟨y2, g, φw.symm ≪≫ (f₁.app ⟨b⟩).toFunctor.mapIso α⟩).hom = 𝟙 _ :=
            hcomm _
          rw [h2]
          simp
          erw [CategoryTheory.Category.comp_id]
          rfl)
  refine ⟨mA.vcomp top, ?_⟩
  exact isTwoCartesian_paste_left hcart hapex rfl (hid v).symm

end HodgeAtoms.Stack
