module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.lft_descends_along_flat_lfp_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_lft_common_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.stack_identity_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

@[expose] public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma stackOver_str_eq_of_iso {B : Scheme.{u}} (X : StackOver B) {T : Scheme.{u}}
    {x y : X.X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) :
    X.str x = X.str y :=
  Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj B) ((X.toBase.app (.mk (op T))).toFunctor.map e.hom)

private lemma stackOver_str_naturality {B : Scheme.{u}} (X : StackOver B) {S T : Scheme.{u}}
    (k : S ⟶ T) (x : X.X.toSchPseudofunctor.obj (.mk (op T))) :
    X.str ((X.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) = k ≫ X.str x :=
  Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj B)
    ((Cat.Hom.toNatIso (X.toBase.naturality k.op.toLoc)).hom.app x)

private lemma stackOver_str_of_schemeMap {B U W : Scheme.{u}} (X : StackOver B)
    (m : StackInGroupoids.Hom (schemeStack U) X.X) (k : W ⟶ U) :
    X.str ((m.app (.mk (op W))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨k⟩⟩)) =
      k ≫ X.str ((m.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
  have h1 : (show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨k⟩⟩) =
      ((schemeStack U).toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) :=
    congrArg (fun f : W ⟶ U => (show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨f⟩⟩))
      (Category.comp_id k).symm
  rw [h1]
  have hnat := (Cat.Hom.toNatIso (m.naturality k.op.toLoc)).app
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  exact (stackOver_str_eq_of_iso X hnat).trans
    (stackOver_str_naturality X k ((m.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩))

private lemma twoFiber_iso_hom {F₁ G₁ H₁ : SchPseudofunctor.{u}} (p : F₁.StrongTrans G₁)
    (q : H₁.StrongTrans G₁) {b₀ b₁ : Scheme.{u}ᵒᵖ} (u : b₀ ⟶ b₁)
    (x : CategoricalPullback (p.app ⟨b₀⟩).toFunctor (q.app ⟨b₀⟩).toFunctor) :
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q u).obj x).iso.hom =
      (p.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
        (G₁.map u.toLoc).toFunctor.map x.iso.hom ≫
          (q.naturality u.toLoc).inv.toNatTrans.app x.snd :=
  rfl

private noncomputable def cpSwap {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ E) (G : D ⥤ E) : CategoricalPullback F G ⥤ CategoricalPullback G F where
  obj c := ⟨c.snd, c.fst, c.iso.symm⟩
  map {c d} φ := ⟨φ.snd, φ.fst, by
    have hw : F.map φ.fst ≫ d.iso.hom = c.iso.hom ≫ G.map φ.snd := φ.w
    exact (Iso.comp_inv_eq d.iso).mpr (by
      show G.map φ.snd = (c.iso.inv ≫ F.map φ.fst) ≫ d.iso.hom
      rw [Category.assoc, Iso.eq_inv_comp]
      exact hw.symm)⟩
  map_id _ := CategoricalPullback.hom_ext rfl rfl
  map_comp _ _ := CategoricalPullback.hom_ext rfl rfl

private lemma schemeStack_mor_eq {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (p q : x ⟶ y) : p = q :=
  Discrete.hom_eq

private noncomputable def schemeStack_isoMk {S T : Scheme.{u}} {f g : T ⟶ S} (h : f = g) :
    (⟨⟨f⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op T⟩) ≅ ⟨⟨g⟩⟩ :=
  eqToIso (congrArg (fun k => ULift.up (Discrete.mk k)) h)

private lemma schemeStack_eq_of_hom {S T : Scheme.{u}} {f g : T ⟶ S}
    (h : (⟨⟨f⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op T⟩) ⟶ ⟨⟨g⟩⟩) : f = g :=
  Discrete.eq_of_hom h

private noncomputable def swapSpaceRepId {G : SchPseudofunctor.{u}} {U V : Scheme.{u}}
    {v : (schemeStack V).toSchPseudofunctor.StrongTrans G}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep v a) :
    SpaceRep a (Pseudofunctor.StrongTrans.vcomp (𝟙 (schemeStack V).toSchPseudofunctor) v) where
  space := R.space
  isAlgebraicSpace := R.isAlgebraicSpace
  equiv b :=
    let v' : (schemeStack V).toSchPseudofunctor.StrongTrans G :=
      Pseudofunctor.StrongTrans.vcomp (𝟙 (schemeStack V).toSchPseudofunctor) v
    let sw : CategoricalPullback (v.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (a.app ⟨b⟩).toFunctor (v'.app ⟨b⟩).toFunctor :=
      cpSwap (v.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor
    R.equiv b ⋙ sw
  isEquivalence b := by
    let v' : (schemeStack V).toSchPseudofunctor.StrongTrans G :=
      Pseudofunctor.StrongTrans.vcomp (𝟙 (schemeStack V).toSchPseudofunctor) v
    let sw : CategoricalPullback (v.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (a.app ⟨b⟩).toFunctor (v'.app ⟨b⟩).toFunctor :=
      cpSwap (v.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor
    let swInv : CategoricalPullback (a.app ⟨b⟩).toFunctor (v'.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (v.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor :=
      cpSwap (a.app ⟨b⟩).toFunctor (v'.app ⟨b⟩).toFunctor
    have hsw : sw.IsEquivalence := Functor.IsEquivalence.mk' swInv
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => CategoricalPullback.hom_ext (schemeStack_mor_eq _ _) (schemeStack_mor_eq _ _)))
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => CategoricalPullback.hom_ext (schemeStack_mor_eq _ _) (schemeStack_mor_eq _ _)))
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b) hsw
  naturality {b b'} u := by
    let v' : (schemeStack V).toSchPseudofunctor.StrongTrans G :=
      Pseudofunctor.StrongTrans.vcomp (𝟙 (schemeStack V).toSchPseudofunctor) v
    let sw (d : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (v.app ⟨d⟩).toFunctor (a.app ⟨d⟩).toFunctor ⥤
        CategoricalPullback (a.app ⟨d⟩).toFunctor (v'.app ⟨d⟩).toFunctor :=
      cpSwap (v.app ⟨d⟩).toFunctor (a.app ⟨d⟩).toFunctor
    have hswNat : TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v a u ⋙ sw b' ≅
        sw b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a v' u := by
      refine NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · have hVnat : (v'.naturality u.toLoc).hom.toNatTrans.app c.fst =
            (v.naturality u.toLoc).hom.toNatTrans.app c.fst := by
          have hc := congrArg (fun m => m.toNatTrans.app c.fst)
            (Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom
              (𝟙 (schemeStack V).toSchPseudofunctor) v u.toLoc)
          change (v'.naturality u.toLoc).hom.toNatTrans.app c.fst =
            𝟙 _ ≫ (v.app ⟨b'⟩).toFunctor.map (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫
              (v.naturality u.toLoc).hom.toNatTrans.app c.fst ≫ 𝟙 _ at hc
          simpa only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id] using hc
        have hVinv : (v'.naturality u.toLoc).inv.toNatTrans.app c.fst =
            (v.naturality u.toLoc).inv.toNatTrans.app c.fst := by
          have h1 : (v.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
              (v'.naturality u.toLoc).inv.toNatTrans.app c.fst = 𝟙 _ := by
            rw [← hVnat]
            exact Cat.Hom.hom_inv_id_toNatTrans_app _ _
          have h3 : (v.naturality u.toLoc).inv.toNatTrans.app c.fst ≫
              (v.naturality u.toLoc).hom.toNatTrans.app c.fst = 𝟙 _ :=
            Cat.Hom.inv_hom_id_toNatTrans_app _ _
          exact (Category.id_comp _).symm.trans
            ((congrArg (· ≫ _) h3.symm).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) h1).trans (Category.comp_id _))))
        have hcomp : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v a u).obj c).iso.hom ≫
            ((a.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
              (G.map u.toLoc).toFunctor.map c.iso.inv ≫
              (v.naturality u.toLoc).inv.toNatTrans.app c.fst) = 𝟙 _ := by
          change ((v.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
            (G.map u.toLoc).toFunctor.map c.iso.hom ≫
            (a.naturality u.toLoc).inv.toNatTrans.app c.snd) ≫
            ((a.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
              (G.map u.toLoc).toFunctor.map c.iso.inv ≫
              (v.naturality u.toLoc).inv.toNatTrans.app c.fst) = 𝟙 _
          have ha_inv : (a.naturality u.toLoc).inv.toNatTrans.app c.snd ≫
              (a.naturality u.toLoc).hom.toNatTrans.app c.snd = 𝟙 _ :=
            Cat.Hom.inv_hom_id_toNatTrans_app _ _
          have hv_hom : (v.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
              (v.naturality u.toLoc).inv.toNatTrans.app c.fst = 𝟙 _ :=
            Cat.Hom.hom_inv_id_toNatTrans_app _ _
          simp only [Category.assoc]
          rw [← Category.assoc ((a.naturality u.toLoc).inv.toNatTrans.app c.snd), ha_inv,
            Category.id_comp, ← Category.assoc ((G.map u.toLoc).toFunctor.map c.iso.hom),
            ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
            Category.id_comp, hv_hom]
        have hinv_eq : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v a u).obj c).iso.inv =
            (a.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
              (G.map u.toLoc).toFunctor.map c.iso.inv ≫
              (v.naturality u.toLoc).inv.toNatTrans.app c.fst := by
          exact (cancel_epi ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v a u).obj c).iso.hom).mp
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v a u).obj c).iso.hom_inv_id.trans hcomp.symm)
        have hEq : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a v' u).obj ((sw b).obj c)).iso.hom =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v a u).obj c).iso.inv := by
          have hLHS := twoFiber_iso_hom a v' u ((sw b).obj c)
          exact hLHS.trans ((congrArg (fun f =>
            (a.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
              (G.map u.toLoc).toFunctor.map c.iso.inv ≫ f) hVinv).trans hinv_eq.symm)
        exact ((congrArg (· ≫ _) ((a.app ⟨b'⟩).toFunctor.map_id _)).trans (Category.id_comp _)).trans
          (hEq.trans ((Category.comp_id _).symm.trans
            (congrArg (_ ≫ ·) ((v'.app ⟨b'⟩).toFunctor.map_id _).symm)))
      · intro c₁ c₂ φ
        apply CategoricalPullback.hom_ext <;> exact schemeStack_mor_eq _ _
    exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (R.naturality u) (sw b') ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (R.equiv b) hswNat ≪≫
      (Functor.associator _ _ _).symm

private theorem etalePresentation_representable {V : AlgSpace.{u}} (π : EtalePresentation V.obj) :
    let p : StackInGroupoids.Hom (schemeStack π.U) (ofAlgSpace V) := HodgeAtoms.Stack.ofPresheafHom π.a
    IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p := by
  let p : StackInGroupoids.Hom (schemeStack π.U) (ofAlgSpace V) := HodgeAtoms.Stack.ofPresheafHom π.a
  have hp_hom : homOfStrongTrans p = π.a := by ext b x; rfl
  have hrep : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace V).toSchPseudofunctor),
      ∃ R : SpaceRep p t, HoldsViaSome @Etale R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
    intro T t
    let g : yoneda.obj T ⟶ V.obj := homOfStrongTrans t
    obtain ⟨W, w, fst, hpb⟩ := π.isEtaleAtlas.etale.1 g
    have hpb' : IsPullback fst (yoneda.map w) (homOfStrongTrans p) g := by
      simpa [hp_hom] using hpb
    obtain ⟨R, e, hR⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj π.U) (Y := V) (m := p) (t := t)
      (IsAlgebraicSpace.yoneda_obj W) hpb'
    let R' : SpaceRep p t := R
    have e' : R'.space = yoneda.obj W := e
    have hR' : R'.toBase = eqToHom e' ≫ yoneda.map w := hR
    let πW : EtalePresentation R'.space :=
      { U := W
        a := eqToHom e'.symm
        isEtaleAtlas := EtaleAtlas.of_isIso (eqToHom e'.symm) }
    have hcomp : yoneda.preimage (πW.a ≫ R'.toBase) = w := by simp [πW, hR']
    refine ⟨R', ⟨πW, ?_⟩, ⟨πW, ?_⟩⟩
    · rw [hcomp]; exact π.isEtaleAtlas.etale.2 g fst w hpb
    · rw [hcomp]; exact π.isEtaleAtlas.surjective.2 g fst w hpb
  refine ⟨⟨fun T => isGroupoid (yoneda.obj π.U) T, fun T => isGroupoid V.obj T, fun T t => ?_⟩,
    ⟨fun T => isGroupoid (yoneda.obj π.U) T, fun T => isGroupoid V.obj T, fun T t => ?_⟩⟩
  · obtain ⟨R, hE, -⟩ := hrep T t; exact ⟨R, hE⟩
  · obtain ⟨R, -, hS⟩ := hrep T t; exact ⟨R, hS⟩

private theorem stackMap_locallyOfFiniteType_of_source
    {B : Scheme.{u}} {X S : StackOver B} (p : StackOver.Hom X S)
    (hX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X)
    (hS : IsAlgebraicStack S.X) :
    ∃ (V : SmoothAtlas S.X.toSchPseudofunctor)
      (A : SmoothAtlas (twoFibreProductStack p.left V.map).toSchPseudofunctor),
      LocallyOfFiniteType
        ((⟨twoFibreProductStack p.left V.map,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left V.map⟩ : StackOver V.U).atlasStr A) := by
  rcases hX with ⟨hXalg, A₀, hA₀_lft⟩
  obtain ⟨V⟩ := hS.nonempty_smoothAtlas
  obtain ⟨R_VU, π, hSm_VU⟩ := V.isSmooth.2.2 A₀.U (A₀.map.vcomp p.left)
  let b : StackInGroupoids.Hom (schemeStack V.U) (schemeStack V.U) :=
    𝟙 (schemeStack V.U).toSchPseudofunctor
  have hbSm : IsRepresentableWith (HoldsViaSome @Smooth) b :=
    stackIdentity_isRepresentableWithSmooth (schemeStack V.U)
  have hbSurj : IsRepresentableWith (HoldsViaSome @Surjective) b := by
    refine IsRepresentableWith.of_fiberwiseEquiv (𝟙 (schemeStack V.U))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack V.U)) _ ?_
    intro T
    refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
    have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by simp
    rw [hid]
    exact inferInstanceAs (Surjective (𝟙 T))
  let R : SpaceRep (A₀.map.vcomp p.left) (b.vcomp V.map) := swapSpaceRepId R_VU
  obtain ⟨c, -, e₂, -, hcSm, hcSurj⟩ :=
    twoFibreProduct_atlasComparison_smoothSurj p.left V.map A₀.map b
      A₀.isSmooth A₀.isSurjective hbSm hbSurj R
  let Vspace : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  let p_π : StackInGroupoids.Hom (schemeStack π.U) (ofAlgSpace Vspace) :=
    HodgeAtoms.Stack.ofPresheafHom π.a
  obtain ⟨hpEt, hpSurj⟩ := etalePresentation_representable (V := Vspace) π
  let A : SmoothAtlas (twoFibreProductStack p.left V.map).toSchPseudofunctor :=
    ⟨π.U, p_π.vcomp c,
      compositionRepresentableEtaleSmooth p_π c hpEt hcSm,
      compositionRepresentableSurjective p_π c hpEt hpSurj hcSurj⟩
  refine ⟨V, A, ?_⟩
  let wU : π.U ⟶ A₀.U := yoneda.preimage (π.a ≫ R_VU.toBase)
  let wV : π.U ⟶ V.U := yoneda.preimage (π.a ≫ R_VU.toSource)
  have hAtlasEq :
      (⟨twoFibreProductStack p.left V.map,
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left V.map⟩ : StackOver V.U).atlasStr A = wV := by
    let zπ : R.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
    have he2_app := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ ⟨op π.U⟩)).app
      (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨zπ⟩⟩)
    have h1 : (((c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left V.map).app ⟨op π.U⟩).toFunctor.obj ⟨⟨zπ⟩⟩).down.as =
        (((R.bicategoricalEquivalence.hom ≫
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (A₀.map.vcomp p.left) (b.vcomp V.map) ≫ b)).app ⟨op π.U⟩).toFunctor.obj ⟨⟨zπ⟩⟩).down.as :=
      Discrete.eq_of_hom he2_app.hom
    have h2 : wV = (R_VU.toSource.app (op π.U)) zπ := by
      have hpre := yoneda.map_preimage (π.a ≫ R_VU.toSource)
      exact (Category.id_comp wV).symm.trans
        (congrArg (fun ψ : yoneda.obj π.U ⟶ yoneda.obj V.U => ψ.app (op π.U) (𝟙 π.U)) hpre)
    exact h1.trans h2.symm
  have hTri : wV ≫ S.atlasStr V = wU ≫ X.atlasStr A₀ := by
    let zπ : R_VU.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
    let obj := (R_VU.equiv (op π.U)).obj ⟨⟨zπ⟩⟩
    have hfst : obj.fst.down.as = wV := by
      have hpre := yoneda.map_preimage (π.a ≫ R_VU.toSource)
      exact (congrArg (fun ψ : yoneda.obj π.U ⟶ yoneda.obj V.U => ψ.app (op π.U) (𝟙 π.U)) hpre.symm).trans
        (Category.id_comp wV)
    have hsnd : obj.snd.down.as = wU := by
      have hpre := yoneda.map_preimage (π.a ≫ R_VU.toBase)
      exact (congrArg (fun ψ : yoneda.obj π.U ⟶ yoneda.obj A₀.U => ψ.app (op π.U) (𝟙 π.U)) hpre.symm).trans
        (Category.id_comp wU)
    have hIsoS : (V.map.app (.mk (op π.U))).toFunctor.obj ⟨⟨wV⟩⟩ ≅
        ((A₀.map.vcomp p.left).app (.mk (op π.U))).toFunctor.obj ⟨⟨wU⟩⟩ := by
      refine ((V.map.app (.mk (op π.U))).toFunctor.mapIso
        (schemeStack_isoMk hfst.symm)) ≪≫ obj.iso ≪≫
        ((A₀.map.vcomp p.left).app (.mk (op π.U))).toFunctor.mapIso
          (schemeStack_isoMk hsnd)
    have hS_eq := stackOver_str_eq_of_iso S hIsoS
    have hLHS : S.str ((V.map.app (.mk (op π.U))).toFunctor.obj ⟨⟨wV⟩⟩) = wV ≫ S.atlasStr V :=
      stackOver_str_of_schemeMap S V.map wV
    have hRHS : S.str (((A₀.map.vcomp p.left).app (.mk (op π.U))).toFunctor.obj ⟨⟨wU⟩⟩) =
        wU ≫ X.atlasStr A₀ := by
      have hp_str : ∀ x : X.X.toSchPseudofunctor.obj (.mk (op π.U)),
          S.str ((p.left.app (.mk (op π.U))).toFunctor.obj x) = X.str x := fun x =>
        congrArg (fun m : StackInGroupoids.Hom X.X (schemeStack B) =>
          pt (yoneda.obj B) ((m.app (.mk (op π.U))).toFunctor.obj x)) p.w
      exact (hp_str _).trans (stackOver_str_of_schemeMap X A₀.map wU)
    exact hLHS.symm.trans (hS_eq.trans hRHS)
  have : Smooth wU := hSm_VU
  have : LocallyOfFiniteType wU := inferInstance
  have : LocallyOfFiniteType (X.atlasStr A₀) := hA₀_lft
  have hcomp_lft : LocallyOfFiniteType (wU ≫ X.atlasStr A₀) := inferInstance
  rw [← hTri] at hcomp_lft
  rw [hAtlasEq]
  exact locallyOfFiniteType_of_comp wV (S.atlasStr V)

private theorem stackMap_baseChange_locallyOfFiniteType_atlases
    {B : Scheme.{u}} {X S : StackOver B} (p : StackOver.Hom X S)
    (_hX : IsAlgebraicStack X.X) (_hS : IsAlgebraicStack S.X)
    (hPresentation :
      ∃ (V : SmoothAtlas S.X.toSchPseudofunctor)
        (A : SmoothAtlas (twoFibreProductStack p.left V.map).toSchPseudofunctor),
        LocallyOfFiniteType
          ((⟨twoFibreProductStack p.left V.map,
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left V.map⟩ : StackOver V.U).atlasStr A))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) S.X) :
    ∀ (A : SmoothAtlas (twoFibreProductStack p.left t).toSchPseudofunctor),
      LocallyOfFiniteType
        ((⟨twoFibreProductStack p.left t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t⟩ :
          StackOver T).atlasStr A) := by
  intro A
  obtain ⟨W, w', hw'_smooth, hw'_surj, hw'_lfp⟩ :=
    stack_base_change_lft_common_cover p.left hPresentation t A
  have := hw'_smooth
  have := hw'_surj
  exact lft_descends_along_flat_lfp_surjective w' _ hw'_lfp

/-- A morphism from a stack locally of finite type over the base to an algebraic stack over
the same base has locally finite-type base changes along schemes mapping to its target. -/
@[blueprint "stack_base_change_locally_finite_type"]
theorem stackBaseChange_locallyOfFiniteType
    {B T : Scheme.{u}} {X S : StackOver B} (p : StackOver.Hom X S)
    (hX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X)
    (hS : IsAlgebraicStack S.X) (t : StackInGroupoids.Hom (schemeStack T) S.X) :
    dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (⟨twoFibreProductStack p.left t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t⟩ : StackOver T) := by
  rcases hX with ⟨hXalg, A, hA_lft⟩
  have hYalg : IsAlgebraicStack (twoFibreProductStack p.left t) := by
    exact twoFibreProduct_isAlgebraicStack p.left t hXalg hS
      (schemeStack_isDeligneMumford T).isAlgebraicStack
  let Y : StackOver T :=
    ⟨twoFibreProductStack p.left t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t⟩
  have hX' : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X :=
    ⟨hXalg, A, hA_lft⟩
  have hPresentation := stackMap_locallyOfFiniteType_of_source p hX' hS
  have hAtlas : ∀ (A' : SmoothAtlas Y.X.toSchPseudofunctor),
      LocallyOfFiniteType (Y.atlasStr A') := by
    intro A'
    simpa [Y] using
      (stackMap_baseChange_locallyOfFiniteType_atlases p hXalg hS hPresentation T t A')
  exact (finite_type_atlas_criterion Y hYalg).1.mp hAtlas

end HodgeAtoms.Stack
