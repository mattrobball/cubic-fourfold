module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Equivalence
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.CategoryTheory.Sites.Over.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w v₂ u₂

set_option backward.isDefEq.respectTransparency false in
/-- The functor from the total category of the universe-lifted pseudofunctor
`(F.comp catULift).comp catObjectULift` to the small universe-lifted total
category of `F`, forgetting both lifts fibrewise. -/
def cotangentBigFlatSiteFunctor {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    ((F.comp catULift.{1}).comp catObjectULift.{2}).CoGrothendieck ⥤
      AsSmall.{1} F.CoGrothendieck where
  obj X := AsSmall.up.obj ⟨X.base, X.fiber.down⟩
  map φ := AsSmall.up.map ⟨φ.base, φ.fiber.down⟩
  map_id X := by
    apply ULift.ext
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id]
      change ULift.down (Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 X)) =
        Pseudofunctor.CoGrothendieck.Hom.fiber
          (𝟙 (⟨X.base, X.fiber.down⟩ : F.CoGrothendieck))
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
        Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
      simp [Pseudofunctor.comp_mapId, catObjectULift, catULift, StrictPseudofunctor.mk'',
        NatTrans.toCatHom₂_toNatTrans, CategoryTheory.Functor.whiskerLeft_app,
        CategoryTheory.Functor.whiskerRight_app, eqToHom_refl, Category.comp_id]
      rfl
  map_comp {X Y Z} φ ψ := by
    apply ULift.ext
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id]
      simp only [AsSmall.up]
      simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
        Pseudofunctor.comp_mapComp, eqToHom_refl]
      dsimp only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
        Prefunctor.comp]
      simp [Pseudofunctor.comp_mapComp, catObjectULift, catULift, StrictPseudofunctor.mk'',
        NatTrans.toCatHom₂_toNatTrans, CategoryTheory.Functor.whiskerLeft_app,
        CategoryTheory.Functor.whiskerRight_app, eqToHom_refl, Category.comp_id,
        catULift_map_map]
      change ULift.down (Pseudofunctor.CoGrothendieck.Hom.fiber φ) ≫
          (F.map φ.base.op.toLoc).toFunctor.map
            (ULift.down (Pseudofunctor.CoGrothendieck.Hom.fiber ψ)) ≫
          (F.mapComp ψ.base.op.toLoc φ.base.op.toLoc).inv.toNatTrans.app
            ((ULift.down Z.fiber)) =
        ULift.down (Pseudofunctor.CoGrothendieck.Hom.fiber φ) ≫
          (F.map φ.base.op.toLoc).toFunctor.map
            (ULift.down (Pseudofunctor.CoGrothendieck.Hom.fiber ψ)) ≫
          (F.mapComp ψ.base.op.toLoc φ.base.op.toLoc).inv.toNatTrans.app
            (ULift.down Z.fiber)
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse functor to `cotangentBigFlatSiteFunctor`, reinstating both
universe lifts fibrewise. -/
def cotangentBigFlatSiteInverse {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    AsSmall.{1} F.CoGrothendieck ⥤
      ((F.comp catULift.{1}).comp catObjectULift.{2}).CoGrothendieck where
  obj Z := ⟨(ULift.down Z).base, ULift.up (ULift.down Z).fiber⟩
  map ψ := ⟨(ULift.down ψ).base, ULift.up (ULift.down ψ).fiber⟩
  map_id Z := by
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id]
      apply ULift.ext
      change Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 (ULift.down Z)) = _
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
      simp only [eqToHom_refl, Category.comp_id, ULiftHom.objDown]
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
      simp [Pseudofunctor.comp_mapId, catObjectULift, catULift, StrictPseudofunctor.mk'',
        NatTrans.toCatHom₂_toNatTrans, CategoryTheory.Functor.whiskerLeft_app,
        CategoryTheory.Functor.whiskerRight_app, eqToHom_refl, Category.comp_id]
      rfl
  map_comp {X Y Z} φ ψ := by
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · erw [eqToHom_refl, Category.comp_id]
      simp only [CategoryTheory.down_comp,
        Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, eqToHom_refl]
      apply ULift.ext
      dsimp only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
        Prefunctor.comp]
      simp [catObjectULift, catULift, StrictPseudofunctor.mk'',
        NatTrans.toCatHom₂_toNatTrans, CategoryTheory.Functor.whiskerLeft_app,
        CategoryTheory.Functor.whiskerRight_app, catULift_map_map, eqToHom_refl,
        Category.comp_id]
      rfl

/-- The equivalence between the total category of the universe-lifted
pseudofunctor `(F.comp catULift).comp catObjectULift` and the small
universe-lifted total category of `F`. -/
def cotangentBigFlatSiteEquivalence {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    ((F.comp catULift.{1}).comp catObjectULift.{2}).CoGrothendieck ≌
      AsSmall.{1} F.CoGrothendieck where
  functor := cotangentBigFlatSiteFunctor F
  inverse := cotangentBigFlatSiteInverse F
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    change (cotangentBigFlatSiteFunctor F).map (𝟙 X) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The site equivalence of `cotangentBigFlatSiteEquivalence` lies over the
identity on the base category. -/
theorem cotangentBigFlatSiteEquivalence_forget {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    (cotangentBigFlatSiteEquivalence F).functor ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F =
      Pseudofunctor.CoGrothendieck.forget
        ((F.comp catULift.{1}).comp catObjectULift.{2}) := by
  exact CategoryTheory.Functor.hext (fun X => rfl) (fun X Y φ => HEq.rfl)

/-- The total-category projection of a pseudofunctor with groupoid fibres is
continuous for the restricted topology. -/
theorem cotangentForget_isContinuous_restricted {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂})
    [∀ T : 𝒮, IsGroupoid (F.obj ⟨op T⟩)] (K : GrothendieckTopology 𝒮) :
    (Pseudofunctor.CoGrothendieck.forget F).IsContinuous
      ((Pseudofunctor.CoGrothendieck.forget F).restrictedTopology K) K := by
  let G := Pseudofunctor.CoGrothendieck.forget F
  have hfactor : ∀ {W Y Z : F.CoGrothendieck} (a' : W ⟶ Z) (g : Y ⟶ Z)
      (f : W.base ⟶ Y.base) (h : f ≫ g.base = a'.base),
      ∃ b' : W ⟶ Y, b'.base = f ∧ b' ≫ g = a' := by
    intro W Y Z a' g f h
    let := ‹∀ T : 𝒮, IsGroupoid (F.obj ⟨op T⟩)› W.base
    let k := (F.map f.op.toLoc).toFunctor.map g.fiber
    let t := (F.mapComp g.base.op.toLoc f.op.toLoc).hom.toNatTrans.app Z.fiber
    have e : (F.map a'.base.op.toLoc).toFunctor.obj Z.fiber =
        (F.map (f ≫ g.base).op.toLoc).toFunctor.obj Z.fiber := by rw [h]
    let b' : W ⟶ Y := ⟨f, a'.fiber ≫ eqToHom e ≫ t ≫ inv k⟩
    refine ⟨b', rfl, ?_⟩
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
    dsimp [b', k, t]
    simp
  have hpp : ∀ {Y Z : F.CoGrothendieck} (a' : Y ⟶ Z) (T : Sieve Z),
      (T.pullback a').functorPushforward G =
        (T.functorPushforward G).pullback a'.base := by
    intro Y Z a' T
    apply le_antisymm
    · rintro T' f ⟨W, b', c, hb', rfl⟩
      refine ⟨W, b' ≫ a', c, hb', ?_⟩
      change (c ≫ b'.base) ≫ a'.base = c ≫ (b'.base ≫ a'.base)
      exact Category.assoc _ _ _
    · rintro T' f ⟨V, g, c, hg, he⟩
      let W : F.CoGrothendieck :=
        ⟨T', (F.map f.op.toLoc).toFunctor.obj Y.fiber⟩
      let b' : W ⟶ Y := ⟨f, 𝟙 _⟩
      obtain ⟨d, hd, hdg⟩ := hfactor (b' ≫ a') g c he.symm
      refine ⟨W, b', 𝟙 T', ?_, by change f = 𝟙 T' ≫ f; simp only [Category.id_comp]⟩
      change T (b' ≫ a')
      rw [← hdg]
      exact T.downward_closed hg d
  have hcomp : CompatiblePreserving K G := by
    constructor
    intro P Z R x hx Y₁ Y₂ T f₁ f₂ g₁ g₂ hg₁ hg₂ he
    let W : F.CoGrothendieck :=
      ⟨T, (F.map f₁.op.toLoc).toFunctor.obj Y₁.fiber⟩
    let b₁ : W ⟶ Y₁ := ⟨f₁, 𝟙 _⟩
    obtain ⟨b₂, hb₂, hb⟩ := hfactor (b₁ ≫ g₁) g₂ f₂ he.symm
    have hh := hx b₁ b₂ hg₁ hg₂ hb.symm
    change P.obj.map b₁.base.op (x g₁ hg₁) = P.obj.map b₂.base.op (x g₂ hg₂) at hh
    dsimp [W, b₁] at hh
    rw [hb₂] at hh
    exact hh
  constructor
  intro P
  change Presieve.IsSheaf (Precoverage.comap G K.toPrecoverage).toGrothendieck (G.op ⋙ P.obj)
  rw [Precoverage.isSheaf_toGrothendieck_iff]
  intro Z Y a' R hR
  have hcover : ((Sieve.generate R).pullback a').functorPushforward G ∈ K Y.base := by
    rw [hpp]
    apply K.pullback_stable
    show Sieve.functorPushforward G (Sieve.generate R) ∈ K (G.obj Z)
    simpa only [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
      Sieve.generate_map_eq_functorPushforward, G,
      Pseudofunctor.CoGrothendieck.forget_obj] using hR
  intro x hx
  have H := (isSheaf_iff_isSheaf_of_type _ _).mp P.property _ hcover
  refine ⟨H.amalgamate (x.functorPushforward G) (hx.functorPushforward hcomp), ?_, ?_⟩
  · intro V f hf
    exact (H.isAmalgamation (hx.functorPushforward hcomp) (G.map f) _).trans
      (hcomp.apply_map P hx hf)
  · intro y hy
    apply H.isSeparatedFor.ext
    rintro T f ⟨V, g, c, hg, rfl⟩
    have hm := H.isAmalgamation (hx.functorPushforward hcomp) (G.map g)
      (Presieve.image_mem_functorPushforward G _ hg)
    rw [hcomp.apply_map P hx hg] at hm
    have hh := congrArg (P.obj.map c.op) ((hy g hg).trans hm.symm)
    change P.obj.map c.op (P.obj.map (G.map g).op y) = _ at hh
    change P.obj.map (c ≫ G.map g).op y = _
    have h_eq : ∀ (z : (G.op ⋙ P.obj).obj (op Y)),
        P.obj.map (c ≫ G.map g).op z = P.obj.map c.op (P.obj.map (G.map g).op z) := by
      intro z
      simp
    have hh2 : P.obj.map (c ≫ G.map g).op y =
        P.obj.map c.op (P.obj.map (G.map g).op y) := h_eq y
    have hh3 : P.obj.map (c ≫ G.map g).op
        (H.amalgamate (Presieve.FamilyOfElements.functorPushforward G x)
          (hx.functorPushforward hcomp)) =
        P.obj.map c.op (P.obj.map (G.map g).op
          (H.amalgamate (Presieve.FamilyOfElements.functorPushforward G x)
            (hx.functorPushforward hcomp))) := h_eq _
    exact hh2.trans (hh.trans hh3.symm)

/-- Membership in the topology induced by the total-category projection is
detected on the base. -/
theorem cotangentForget_mem_inducedTopology_iff {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂})
    [∀ T : 𝒮, IsGroupoid (F.obj ⟨op T⟩)] (K : GrothendieckTopology 𝒮)
    (Y : F.CoGrothendieck) (T : Sieve Y) :
    T ∈ (Pseudofunctor.CoGrothendieck.forget F).inducedTopology K Y ↔
      T.functorPushforward (Pseudofunctor.CoGrothendieck.forget F) ∈ K Y.base := by
  constructor
  · intro hT
    haveI : (Pseudofunctor.CoGrothendieck.forget F).IsContinuous
        ((Pseudofunctor.CoGrothendieck.forget F).inducedTopology K) K := inferInstance
    have hcp : CoverPreserving
        ((Pseudofunctor.CoGrothendieck.forget F).inducedTopology K) K
        (Pseudofunctor.CoGrothendieck.forget F) := CoverPreserving.of_isContinuous _ _ _
    exact hcp.cover_preserve hT
  · intro hT
    haveI := cotangentForget_isContinuous_restricted F K
    have h1 : T ∈ (Pseudofunctor.CoGrothendieck.forget F).restrictedTopology K Y :=
      Functor.mem_restrictedTopology_of_functorPushforward_mem hT
    rwa [Functor.restrictedTopology_eq_inducedTopology] at h1

/-- The fibres of the universe-lifted composite pseudofunctor are groupoids
when those of the original pseudofunctor are. -/
theorem cotangentBigFlatSiteEquivalence_isGroupoid {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0, 1})
    [∀ T : 𝒮, IsGroupoid (F.obj ⟨op T⟩)] (T : 𝒮) :
    IsGroupoid (((F.comp catULift.{1}).comp catObjectULift.{2}).obj ⟨op T⟩) := by
  letI := ‹∀ T : 𝒮, IsGroupoid (F.obj ⟨op T⟩)› T
  exact { all_isIso := fun f => ⟨ULift.up (inv (ULift.down f)), by
      apply ULift.ext
      change ULift.down f ≫ inv (ULift.down f) = 𝟙 _
      exact IsIso.hom_inv_id .., by
      apply ULift.ext
      change inv (ULift.down f) ≫ ULift.down f = 𝟙 _
      exact IsIso.inv_hom_id ..⟩ }

/-- The site equivalence of `cotangentBigFlatSiteEquivalence` identifies the
induced topologies on the two total categories. -/
theorem cotangentBigFlatSiteEquivalence_inducedTopology {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : @StackBigFlatSite _ F (fun T => ‹∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)› T)) :
    (cotangentBigFlatSiteEquivalence F).functor.inducedTopology
        ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
          site.siteTopology) =
      (Pseudofunctor.CoGrothendieck.forget
        ((F.comp catULift.{1}).comp catObjectULift.{2})).inducedTopology
        (Scheme.fppfTopology.over Base) := by
  ext X S
  haveI : ∀ T : Over Base, IsGroupoid
      (((F.comp catULift.{1}).comp catObjectULift.{2}).obj ⟨op T⟩) :=
    fun T => cotangentBigFlatSiteEquivalence_isGroupoid F T
  haveI : (cotangentBigFlatSiteEquivalence F).functor.IsCoverDense
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        site.siteTopology) := inferInstance
  haveI : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsCoverDense site.siteTopology :=
    inferInstanceAs (AsSmall.equiv.inverse.IsCoverDense site.siteTopology)
  haveI : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsLocallyFaithful site.siteTopology :=
    inferInstanceAs (AsSmall.equiv.inverse.IsLocallyFaithful site.siteTopology)
  haveI : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsLocallyFull site.siteTopology :=
    inferInstanceAs (AsSmall.equiv.inverse.IsLocallyFull site.siteTopology)
  rw [CategoryTheory.Functor.mem_inducedTopology_iff_of_isCoverDense,
    CategoryTheory.Functor.mem_inducedTopology_iff_of_isCoverDense,
    ← Sieve.functorPushforward_comp, site.siteTopology_eq,
    cotangentForget_mem_inducedTopology_iff,
    ← Sieve.functorPushforward_comp]
  change Sieve.functorPushforward
      (Pseudofunctor.CoGrothendieck.forget
        ((F.comp catULift.{1}).comp catObjectULift.{2})) S ∈
      (Scheme.fppfTopology.over Base)
        (AsSmall.down.obj ((cotangentBigFlatSiteEquivalence F).functor.obj X)).base ↔
    S ∈ ((Pseudofunctor.CoGrothendieck.forget
      ((F.comp catULift.{1}).comp catObjectULift.{2})).inducedTopology
        (Scheme.fppfTopology.over Base)) X
  exact (cotangentForget_mem_inducedTopology_iff ((F.comp catULift.{1}).comp catObjectULift.{2}) (Scheme.fppfTopology.over Base) X S).symm

/-- The universe-lifted big structure sheaf pulls back to a sheaf for the
induced fppf topology on the total category. -/
theorem cotangentBigFlatSiteEquivalence_isSheaf {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1}) :
    Presheaf.IsSheaf
      ((Pseudofunctor.CoGrothendieck.forget
        ((F.comp catULift.{1}).comp catObjectULift.{2})).inducedTopology
        (Scheme.fppfTopology.over Base))
      ((Pseudofunctor.CoGrothendieck.forget
        ((F.comp catULift.{1}).comp catObjectULift.{2})).op ⋙
        (commRingSheafUniverseLift.{1, 0, 0, 1}
          (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj) := by
  exact CategoryTheory.Functor.op_comp_isSheaf_of_isSheaf _ _ _ _
    (Presheaf.IsSheaf.of_le
      (GrothendieckTopology.over_mono Scheme.fppfTopology_le_fpqcTopology Base)
      (commRingSheafUniverseLift.{1, 0, 0, 1}
        (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).property)

set_option backward.isDefEq.respectTransparency false in
/-- The transported structure sheaf along the site equivalence is the
universe-lifted big structure sheaf. -/
noncomputable def cotangentBigFlatSiteEquivalence_ringIso {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : @StackBigFlatSite _ F (fun T => ‹∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)› T)) :
    (Pseudofunctor.CoGrothendieck.forget
        ((F.comp catULift.{1}).comp catObjectULift.{2})).op ⋙
        (commRingSheafUniverseLift.{1, 0, 0, 1}
          (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj ≅
      (cotangentBigFlatSiteEquivalence F).functor.op ⋙
        (site.structureSheafAsSmall.{0, 1, 1}).obj := by
  refine NatIso.ofComponents (fun x => ?_) ?_
  · let y : ((F.comp catULift.{1}).comp catObjectULift.{2}).CoGrothendieck := unop x
    let hx : site.carrierSheaf.obj.obj (op ⟨y.base, y.fiber.down⟩) =
        Scheme.Γ.obj (op y.base.left) :=
      congrFun (congrArg Functor.obj site.carrierSheaf_eq) (op ⟨y.base, y.fiber.down⟩)
    let e : ULift.{1} (Scheme.Γ.obj (op y.base.left)) ≃+*
        ULift.{1} (site.carrierSheaf.obj.obj (op ⟨y.base, y.fiber.down⟩)) :=
      ULift.ringEquiv.trans
        ((CategoryTheory.Iso.commRingCatIsoToRingEquiv (eqToIso hx.symm)).trans
          ULift.ringEquiv.symm)
    exact e.toCommRingCatIso
  · intro x y φ
    have hmap : ∀ {a b : F.CoGrothendieck} (g : a ⟶ b),
        site.carrierSheaf.obj.map (op g) =
          eqToHom (congrFun (congrArg Functor.obj site.carrierSheaf_eq) (op b)) ≫
            Scheme.Γ.map (op ((Pseudofunctor.CoGrothendieck.forget F).map g).left) ≫
            eqToHom (congrFun (congrArg Functor.obj site.carrierSheaf_eq) (op a)).symm := by
      intro a b g
      exact CategoryTheory.Functor.congr_hom site.carrierSheaf_eq (op g)
    simp only [StackBigFlatSite.structureSheafAsSmall, commRingSheafUniverseLift,
      CategoryTheory.Functor.comp_map, CategoryTheory.Functor.op_map]
    change _ ≫ _ = _ ≫ CommRingCat.ofHom
      (ULift.ringEquiv.symm.toRingHom.comp
        ((CommRingCat.Hom.hom
          (site.carrierSheaf.obj.map
            (op (AsSmall.down.map
              ((cotangentBigFlatSiteEquivalence F).functor.map φ.unop))))).comp
          ULift.ringEquiv.toRingHom))
    ext s
    simp only [CategoryTheory.comp_apply, RingEquiv.toCommRingCatIso_hom]
    rw [hmap]
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp]
    repeat rw [CommRingCat.ofHom_apply]
    repeat rw [RingHom.comp_apply]
    have hcast0 : ∀ {R S : CommRingCat.{0}} (h : R = S) (u : R),
        (eqToHom h).hom u =
          cast (congrArg (fun X : CommRingCat.{0} => (X : Type 0)) h) u := by
      intro R S h u
      cases h
      rfl
    have hcast1 : ∀ {R S : CommRingCat.{1}} (h : R = S) (u : R),
        (eqToHom h).hom u =
          cast (congrArg (fun X : CommRingCat.{1} => (X : Type 1)) h) u := by
      intro R S h u
      cases h
      rfl
    repeat rw [hcast0]
    repeat rw [hcast1]
    dsimp only [CommRingCat.ofHom]
    repeat rw [CategoryTheory.ConcreteCategory.hom_ofHom]
    have hE0 : ∀ {R S : CommRingCat.{0}} (h : R = S) (t : R),
        (eqToIso h).commRingCatIsoToRingEquiv t =
          cast (congrArg (fun X : CommRingCat.{0} => (X : Type 0)) h) t := by
      intro R S h t
      rw [← RingEquiv.coe_toRingHom, Iso.commRingCatIsoToRingEquiv_toRingHom]
      exact hcast0 h t
    congr 1
    erw [RingHom.comp_apply]
    rw [RingHom.comp_apply]
    erw [RingEquiv.coe_toRingHom]
    erw [RingEquiv.coe_toRingHom]
    erw [RingEquiv.coe_toRingHom]
    erw [RingEquiv.coe_toRingHom]
    erw [RingEquiv.trans_apply]
    erw [RingEquiv.trans_apply]
    erw [RingEquiv.trans_apply]
    erw [RingEquiv.coe_toRingHom]
    erw [RingEquiv.coe_toRingHom]
    erw [RingEquiv.coe_toRingHom]
    erw [RingEquiv.apply_symm_apply]
    erw [hE0]
    erw [hE0]
    erw [RingEquiv.coe_toRingHom]
    erw [RingEquiv.apply_symm_apply]
    erw [RingEquiv.coe_toRingHom]
    erw [cast_cast]
    congr 1

/-- The site package identifying the big flat site of the universe-lifted
composite pseudofunctor with the small site of the original pseudofunctor. -/
theorem cotangentNormalSiteData {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : @StackBigFlatSite _ F (fun T => ‹∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)› T)) :
    ∃ (eSite : ((F.comp catULift.{1}).comp catObjectULift.{2}).CoGrothendieck ≌
        AsSmall.{1} F.CoGrothendieck)
      (hR : Presheaf.IsSheaf
        ((Pseudofunctor.CoGrothendieck.forget
          ((F.comp catULift.{1}).comp catObjectULift.{2})).inducedTopology
          (Scheme.fppfTopology.over Base))
        ((Pseudofunctor.CoGrothendieck.forget
          ((F.comp catULift.{1}).comp catObjectULift.{2})).op ⋙
          (commRingSheafUniverseLift.{1, 0, 0, 1}
            (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj))
      (rSite : (Pseudofunctor.CoGrothendieck.forget
          ((F.comp catULift.{1}).comp catObjectULift.{2})).op ⋙
          (commRingSheafUniverseLift.{1, 0, 0, 1}
            (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj ≅
        eSite.functor.op ⋙ (site.structureSheafAsSmall.{0, 1, 1}).obj)
      (hSite : eSite.functor.inducedTopology
          ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
            site.siteTopology) =
        (Pseudofunctor.CoGrothendieck.forget
          ((F.comp catULift.{1}).comp catObjectULift.{2})).inducedTopology
          (Scheme.fppfTopology.over Base)),
    eSite.functor ⋙ AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F =
      Pseudofunctor.CoGrothendieck.forget
        ((F.comp catULift.{1}).comp catObjectULift.{2}) :=
  ⟨cotangentBigFlatSiteEquivalence F, cotangentBigFlatSiteEquivalence_isSheaf F,
    cotangentBigFlatSiteEquivalence_ringIso F site,
    cotangentBigFlatSiteEquivalence_inducedTopology F site,
    cotangentBigFlatSiteEquivalence_forget F⟩

end HodgeAtoms.Stack
