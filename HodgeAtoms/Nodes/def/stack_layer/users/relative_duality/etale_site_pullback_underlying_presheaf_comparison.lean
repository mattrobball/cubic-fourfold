module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.projection_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# A limit square of the small étale site of a stack gives a pullback of underlying presheaves

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…etale_cover_descent.underlying_presheaf_overlap_pullback.etale_site_pullback_underlying_presheaf_comparison`
(stated there over `Spec ℂ` at universe 0; nothing in it uses the complex numbers).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a pseudofunctor `X` on all schemes and a cospan `a : U₁ ⟶ W`, `b : U₂ ⟶ W` of its small
étale site `X_et`, a limit cone `(P, p₁, p₂)` of the cospan in `X_et` gives a pullback square of
the underlying presheaves of sets of the algebraic spaces. The site limit and the presheaf limit
have different universal properties, so this comparison is its own claim. -/
@[blueprint "def.stack_layer.users.relative_duality.etale_site_pullback_underlying_presheaf_comparison"]
theorem etaleSitePullbackUnderlyingPresheafComparison (X : SchPseudofunctor.{u})
    (U₁ U₂ W : AlgebraicSpaceEtaleObject X)
    (a : U₁ ⟶ W) (b : U₂ ⟶ W)
    (P : AlgebraicSpaceEtaleObject X) (p₁ : P ⟶ U₁) (p₂ : P ⟶ U₂)
    (h : p₁ ≫ a = p₂ ≫ b)
    (hLimit : IsLimit (PullbackCone.mk p₁ p₂ h)) :
    IsPullback (EtaleSiteHom.φ p₁).hom (EtaleSiteHom.φ p₂).hom
      (EtaleSiteHom.φ a).hom (EtaleSiteHom.φ b).hom := by
  classical
  let φa : U₁.V.obj ⟶ W.V.obj := (EtaleSiteHom.φ a).hom
  let φb : U₂.V.obj ⟶ W.V.obj := (EtaleSiteHom.φ b).hom
  let Q_presheaf : SchemePresheaf.{u} := pullback φa φb
  have hQ_alg : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace Q_presheaf :=
    isAlgebraicSpace_pullback φa φb U₁.V.property U₂.V.property W.V.property
  let QV : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} := ⟨Q_presheaf, hQ_alg⟩
  let π₁ : QV ⟶ U₁.V := ⟨pullback.fst φa φb⟩
  let π₂ : QV ⟶ U₂.V := ⟨pullback.snd φa φb⟩
  have hpull : IsPullback π₁.hom π₂.hom φa φb := IsPullback.of_hasPullback φa φb
  have sd : ∀ {A : Type u} {x y : ULift.{u + 1} (Discrete A)} (f g : x ⟶ y), f = g :=
    fun _ _ => Discrete.hom_eq
  let dIso : ∀ {A : Type u} {x y : A}, x = y →
      Iso (ULift.up (Discrete.mk x) : ULift.{u + 1} (Discrete A)) (ULift.up (Discrete.mk y)) :=
    fun h => ⟨⟨h⟩, ⟨h.symm⟩, sd _ _, sd _ _⟩
  let isoOfEq : ∀ {F : SchemePresheaf.{u}} {c : Scheme.{u}ᵒᵖ}
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨c⟩},
      pt F (T := c.unop) M = pt F N → (M ≅ N) :=
    fun h => ⟨homOfEq _ h, homOfEq _ h.symm, sd _ _, sd _ _⟩
  let mπ₁ : (ofAlgSpace QV).toSchPseudofunctor.StrongTrans (ofAlgSpace U₁.V).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom π₁.hom
  let ma : (ofAlgSpace U₁.V).toSchPseudofunctor.StrongTrans (ofAlgSpace W.V).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom φa
  let mb : (ofAlgSpace U₂.V).toSchPseudofunctor.StrongTrans (ofAlgSpace W.V).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom φb
  have hπ₁_etale : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) mπ₁ := by
    refine ⟨fun T => ⟨fun {x y} f => ⟨⟨⟨(Discrete.eq_of_hom f).symm⟩, sd _ _, sd _ _⟩⟩⟩,
      U₁.isEtale.1, ?_⟩
    intro T t
    let t' : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace W.V).toSchPseudofunctor :=
      t.vcomp ma
    let R := etaleSiteHomRepresentation U₂ W b T t'
    have hR : HoldsViaSome @AlgebraicGeometry.Etale R.toBase :=
      projection_etale U₂ W b T t'
    have hb := fun c => (Types.isPullback_iff _ _ _ _).1 (hpull.app c)
    have ss₁ : ∀ {c : Scheme.{u}ᵒᵖ}
        {x y : CategoricalPullback (mπ₁.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor}
        (f g : x ⟶ y), f = g :=
      fun _ _ => CategoricalPullback.hom_ext (sd _ _) (sd _ _)
    have ss₂ : ∀ {c : Scheme.{u}ᵒᵖ}
        {x y : CategoricalPullback (mb.app ⟨c⟩).toFunctor (t'.app ⟨c⟩).toFunctor}
        (f g : x ⟶ y), f = g :=
      fun _ _ => CategoricalPullback.hom_ext (sd _ _) (sd _ _)
    have hq_exists : ∀ (c : Scheme.{u}ᵒᵖ)
        (z : CategoricalPullback (mb.app ⟨c⟩).toFunctor (t'.app ⟨c⟩).toFunctor),
        ∃ q : Q_presheaf.obj c,
          π₁.hom.app c q = pt U₁.V.obj (T := c.unop) ((t.app ⟨c⟩).toFunctor.obj z.snd) ∧
          π₂.hom.app c q = pt U₂.V.obj (T := c.unop) z.fst := fun c z =>
      (hb c).2.2 (pt U₁.V.obj (T := c.unop) ((t.app ⟨c⟩).toFunctor.obj z.snd))
        (pt U₂.V.obj (T := c.unop) z.fst)
        (hom_eq W.V.obj z.iso.hom).symm
    let qOf (c : Scheme.{u}ᵒᵖ)
        (z : CategoricalPullback (mb.app ⟨c⟩).toFunctor (t'.app ⟨c⟩).toFunctor) :
        Q_presheaf.obj c :=
      Classical.choose (hq_exists c z)
    have hqOf₁ (c : Scheme.{u}ᵒᵖ)
        (z : CategoricalPullback (mb.app ⟨c⟩).toFunctor (t'.app ⟨c⟩).toFunctor) :
        π₁.hom.app c (qOf c z) = pt U₁.V.obj (T := c.unop) ((t.app ⟨c⟩).toFunctor.obj z.snd) :=
      (Classical.choose_spec (hq_exists c z)).1
    have hqOf₂ (c : Scheme.{u}ᵒᵖ)
        (z : CategoricalPullback (mb.app ⟨c⟩).toFunctor (t'.app ⟨c⟩).toFunctor) :
        π₂.hom.app c (qOf c z) = pt U₂.V.obj (T := c.unop) z.fst :=
      (Classical.choose_spec (hq_exists c z)).2
    let F (c : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (mb.app ⟨c⟩).toFunctor (t'.app ⟨c⟩).toFunctor ⥤
          CategoricalPullback (mπ₁.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor :=
      { obj := fun z => ⟨⟨⟨qOf c z⟩⟩, z.snd, isoOfEq (hqOf₁ c z)⟩
        map := fun {z₁ z₂} k =>
          { fst := homOfEq Q_presheaf ((hb c).2.1 (qOf c z₁) (qOf c z₂)
              ⟨(hqOf₁ c z₁).trans ((hom_eq U₁.V.obj ((t.app ⟨c⟩).toFunctor.map k.snd)).trans
                (hqOf₁ c z₂).symm),
               (hqOf₂ c z₁).trans ((hom_eq U₂.V.obj k.fst).trans (hqOf₂ c z₂).symm)⟩)
            snd := k.snd
            w := sd _ _ }
        map_id := fun _ => ss₁ _ _
        map_comp := fun _ _ => ss₁ _ _ }
    have hF_equiv : ∀ c : Scheme.{u}ᵒᵖ, (F c).IsEquivalence := fun c =>
      { faithful := ⟨fun _ => ss₂ _ _⟩
        full := ⟨fun {z₁ z₂} k =>
          ⟨{ fst := homOfEq U₂.V.obj ((hqOf₂ c z₁).symm.trans
                ((congrArg (π₂.hom.app c) (hom_eq Q_presheaf k.fst)).trans (hqOf₂ c z₂)))
             snd := k.snd
             w := sd _ _ },
           ss₁ _ _⟩⟩
        essSurj := ⟨fun w => by
          let q := pt Q_presheaf (T := c.unop) w.fst
          have hπ₁_q : π₁.hom.app c q =
              pt U₁.V.obj (T := c.unop) ((t.app ⟨c⟩).toFunctor.obj w.snd) :=
            hom_eq U₁.V.obj w.iso.hom
          have hφ_eq : φb.app c (π₂.hom.app c q) =
              φa.app c (pt U₁.V.obj (T := c.unop) ((t.app ⟨c⟩).toFunctor.obj w.snd)) :=
            (ConcreteCategory.congr_hom (hb c).1 q).symm.trans (congrArg (φa.app c) hπ₁_q)
          let z : CategoricalPullback (mb.app ⟨c⟩).toFunctor (t'.app ⟨c⟩).toFunctor :=
            ⟨⟨⟨π₂.hom.app c q⟩⟩, w.snd, isoOfEq hφ_eq⟩
          have hqz : qOf c z = q := (hb c).2.1 (qOf c z) q
            ⟨(hqOf₁ c z).trans hπ₁_q.symm, hqOf₂ c z⟩
          exact ⟨z, ⟨CategoricalPullback.mkIso (isoOfEq hqz) (Iso.refl _) (sd _ _)⟩⟩⟩ }
    let F_nat {c c' : Scheme.{u}ᵒᵖ} (u : c ⟶ c') :
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} mb t' u ⋙ F c' ≅ F c ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} mπ₁ t u :=
      NatIso.ofComponents
        (fun z =>
          have hq_nat : qOf c' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} mb t' u).obj z) =
              Q_presheaf.map u (qOf c z) :=
            (hb c').2.1 _ _
              ⟨(hqOf₁ c' _).trans
                  ((hom_eq U₁.V.obj ((t.naturality u.toLoc).hom.toNatTrans.app z.snd)).trans
                    ((pt_map U₁.V.obj u.unop _).trans
                      ((congrArg (U₁.V.obj.map u) (hqOf₁ c z).symm).trans
                        (NatTrans.naturality_apply π₁.hom u (qOf c z)).symm))),
               (hqOf₂ c' _).trans
                  ((pt_map U₂.V.obj u.unop _).trans
                    ((congrArg (U₂.V.obj.map u) (hqOf₂ c z).symm).trans
                      (NatTrans.naturality_apply π₂.hom u (qOf c z)).symm))⟩
          CategoricalPullback.mkIso (isoOfEq hq_nat) (Iso.refl _) (sd _ _))
        (fun _ => ss₁ _ _)
    let R' : SpaceRep mπ₁ t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun c => R.equiv c ⋙ F c
        isEquivalence := fun c => by
          have := R.isEquivalence c
          have := hF_equiv c
          infer_instance
        naturality := fun {c c'} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) (F c') ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv c) (F_nat u) ≪≫
            (Functor.associator _ _ _).symm }
    have htoBase : R'.toBase = R.toBase := rfl
    exact ⟨R', htoBase ▸ hR⟩
  let Q : AlgebraicSpaceEtaleObject X :=
    { V := QV
      v := mπ₁.vcomp U₁.v
      isEtale := compositionRepresentableEtale _ _ hπ₁_etale U₁.isEtale }
  have hα_ofComponents : ∀ {A B : AlgebraicSpaceEtaleObject X} (φ : A.V ⟶ B.V)
      (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
        (A.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
          (B.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app T x))))
      (naturality : _) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (EtaleSiteHom.ofComponents φ α naturality).α T x = α T x := by
    intro A B φ α naturality T x
    apply Iso.ext
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α naturality).iso ⟨T⟩)).hom.app
        (ULift.up (Discrete.mk x)) = (α T x).hom
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have hmap_id : ∀ {A : AlgebraicSpaceEtaleObject X} (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T)
      (p : (ULift.up (Discrete.mk x)) ⟶ (ULift.up (Discrete.mk x))),
      (A.v.app ⟨T⟩).toFunctor.map p = 𝟙 _ :=
    fun _ _ _ => CategoryTheory.Functor.map_id _ _
  have hkey : ∀ {A B : AlgebraicSpaceEtaleObject X} (f : A ⟶ B) (T : Scheme.{u}ᵒᵖ)
      (x y : A.V.obj.obj T) (hxy : x = y),
      (A.v.app ⟨T⟩).toFunctor.map
          (⟨hxy⟩ : (ULift.up (Discrete.mk x)) ⟶ (ULift.up (Discrete.mk y))) ≫ (f.α T y).hom =
        (f.α T x).hom ≫ (B.v.app ⟨T⟩).toFunctor.map
          (⟨by subst hxy; rfl⟩ : (ULift.up (Discrete.mk (f.φ.hom.app T x))) ⟶
            (ULift.up (Discrete.mk (f.φ.hom.app T y)))) := by
    rintro A B f T x y rfl
    rw [hmap_id, hmap_id, Category.id_comp, Category.comp_id]
  have hcomp_dIso : ∀ {A : AlgebraicSpaceEtaleObject X} (T : Scheme.{u}ᵒᵖ)
      {y₁ y₂ : A.V.obj.obj T} (hy : y₁ = y₂)
      {Z : (X.obj ⟨T⟩)} (f : Z ⟶ (A.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y₁))),
      f ≫ (A.v.app ⟨T⟩).toFunctor.map (dIso hy).hom ≍ f := by
    rintro A T y₁ y₂ rfl Z f
    rw [hmap_id, Category.comp_id]
  let q₁ : Q ⟶ U₁ :=
    { φ := π₁
      iso := @Iso.refl ((ofAlgSpace QV).toSchPseudofunctor ⟶ X) _ Q.v }
  have hq₁_α : ∀ (T : Scheme.{u}ᵒᵖ) (x : QV.obj.obj T),
      (q₁.α T x).hom = 𝟙 _ := fun T x => by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp q₁.iso ⟨T⟩)).hom.app
      (ULift.up (Discrete.mk x)) = 𝟙 _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have hcond : ∀ (T : Scheme.{u}ᵒᵖ) (x : QV.obj.obj T),
      φa.app T (π₁.hom.app T x) = φb.app T (π₂.hom.app T x) := fun T x =>
    ConcreteCategory.congr_hom
      (congrArg (fun (η : Q_presheaf ⟶ W.V.obj) => η.app T) (pullback.condition (f := φa) (g := φb))) x
  let α₂ (T : Scheme.{u}ᵒᵖ) (x : QV.obj.obj T) :
      (Q.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (U₂.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (π₂.hom.app T x))) :=
    a.α T (π₁.hom.app T x) ≪≫
      (W.v.app ⟨T⟩).toFunctor.mapIso (dIso (hcond T x)) ≪≫
      (b.α T (π₂.hom.app T x)).symm
  have hQ_nat : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : QV.obj.obj T),
      (Q.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
        (U₁.v.app ⟨T'⟩).toFunctor.map
          (⟨NatTrans.naturality_apply π₁.hom u x⟩ :
            (ULift.up (Discrete.mk (π₁.hom.app T' (QV.obj.map u x)))) ⟶
              (ULift.up (Discrete.mk (U₁.V.obj.map u (π₁.hom.app T x))))) ≫
        (U₁.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (π₁.hom.app T x))) := by
    intro T T' u x
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  let q₂ : Q ⟶ U₂ := EtaleSiteHom.ofComponents π₂ α₂ (fun {T T'} u x => by
    rw [hQ_nat u x]
    apply (cancel_mono ((X.map u.toLoc).toFunctor.map (b.α T (π₂.hom.app T x)).hom)).1
    dsimp only [α₂]
    erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
      Iso.symm_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_hom]
    have h_lhs_cancel :
        (X.map u.toLoc).toFunctor.map
            ((a.α T (π₁.hom.app T x)).hom ≫
              ((W.v.app ⟨T⟩).toFunctor.map (dIso (hcond T x)).hom ≫
                (b.α T (π₂.hom.app T x)).inv)) ≫
          (X.map u.toLoc).toFunctor.map (b.α T (π₂.hom.app T x)).hom =
        (X.map u.toLoc).toFunctor.map (a.α T (π₁.hom.app T x)).hom ≫
          (X.map u.toLoc).toFunctor.map
            ((W.v.app ⟨T⟩).toFunctor.map (dIso (hcond T x)).hom) := by
      rw [← CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, CategoryTheory.Functor.map_comp]
    erw [Category.assoc (obj := X.obj ⟨T'⟩), Category.assoc (obj := X.obj ⟨T'⟩), h_lhs_cancel]
    erw [reassoc_of% (a.α_naturality u (π₁.hom.app T x))]
    repeat erw [Category.assoc (obj := X.obj ⟨T'⟩)]
    erw [b.α_naturality u (π₂.hom.app T x)]
    erw [reassoc_of% (hkey a T' _ _ (NatTrans.naturality_apply π₁.hom u x))]
    erw [reassoc_of% (hkey b T' _ _ (NatTrans.naturality_apply π₂.hom u x))]
    have hbb' : (b.α T' (π₂.hom.app T' (QV.obj.map u x))).inv ≫
        (b.α T' (π₂.hom.app T' (QV.obj.map u x))).hom = 𝟙 _ := Iso.inv_hom_id _
    erw [reassoc_of% hbb']
    have hW_nat : (W.v.naturality u.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φa.app T (π₁.hom.app T x)))) ≫
        (X.map u.toLoc).toFunctor.map
          ((W.v.app ⟨T⟩).toFunctor.map (dIso (hcond T x)).hom) =
        (W.v.app ⟨T'⟩).toFunctor.map
          (((ofAlgSpace W.V).toSchPseudofunctor.map u.toLoc).toFunctor.map
            (dIso (hcond T x)).hom) ≫
        (W.v.naturality u.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φb.app T (π₂.hom.app T x)))) :=
      ((W.v.naturality u.toLoc).hom.toNatTrans.naturality (dIso (hcond T x)).hom).symm
    erw [hW_nat]
    congr 1
    erw [← CategoryTheory.Functor.map_comp_assoc (W.v.app ⟨T'⟩).toFunctor,
      ← CategoryTheory.Functor.map_comp_assoc (W.v.app ⟨T'⟩).toFunctor,
      ← CategoryTheory.Functor.map_comp_assoc (W.v.app ⟨T'⟩).toFunctor,
      ← CategoryTheory.Functor.map_comp_assoc (W.v.app ⟨T'⟩).toFunctor]
    congr 2
    exact sd _ _)
  have hq_eq : q₁ ≫ a = q₂ ≫ b := by
    refine EtaleSiteHom.ext_α (by ext1; exact pullback.condition) (fun T x => ?_)
    have h1 : ((q₁ ≫ a).α T x).hom = (a.α T (π₁.hom.app T x)).hom := by
      change ((EtaleSiteHom.ofComponents _ _ _).α T x).hom = _
      rw [hα_ofComponents]
      dsimp only [Iso.trans_hom]
      erw [hq₁_α, Category.id_comp]
    have h2 : ((q₂ ≫ b).α T x).hom =
        (a.α T (π₁.hom.app T x)).hom ≫
          (W.v.app ⟨T⟩).toFunctor.map (dIso (hcond T x)).hom := by
      change ((EtaleSiteHom.ofComponents _ _ _).α T x).hom = _
      rw [hα_ofComponents]
      dsimp only [Iso.trans_hom]
      change ((EtaleSiteHom.ofComponents _ _ _).α T x).hom ≫ _ = _
      rw [hα_ofComponents]
      dsimp only [α₂, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl
    rw [h1, h2]
    exact (hcomp_dIso T (hcond T x) (a.α T (π₁.hom.app T x)).hom).symm
  have hQlim : IsLimit (PullbackCone.mk q₁ q₂ hq_eq) := by
    refine PullbackCone.IsLimit.mk hq_eq (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s m hm₁ hm₂ => ?_)
    · let f₁ : s.pt ⟶ U₁ := s.fst
      let f₂ : s.pt ⟶ U₂ := s.snd
      have hsφ : f₁.φ.hom ≫ φa = f₂.φ.hom ≫ φb :=
        congrArg (fun g => (EtaleSiteHom.φ g).hom) s.condition
      let ψ : s.pt.V ⟶ QV := ⟨pullback.lift f₁.φ.hom f₂.φ.hom hsφ⟩
      have hψ₁ : ∀ (T : Scheme.{u}ᵒᵖ) (x : s.pt.V.obj.obj T),
          f₁.φ.hom.app T x = π₁.hom.app T (ψ.hom.app T x) := fun T x =>
        (ConcreteCategory.congr_hom
          (congrArg (fun (η : s.pt.V.obj ⟶ U₁.V.obj) => η.app T)
            (pullback.lift_fst f₁.φ.hom f₂.φ.hom hsφ)) x).symm
      let α_lift (T : Scheme.{u}ᵒᵖ) (x : s.pt.V.obj.obj T) :
          (s.pt.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
            (Q.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (ψ.hom.app T x))) :=
        f₁.α T x ≪≫ (U₁.v.app ⟨T⟩).toFunctor.mapIso (dIso (hψ₁ T x))
      exact EtaleSiteHom.ofComponents ψ α_lift (fun {T T'} u x => by
        rw [hQ_nat u (ψ.hom.app T x)]
        dsimp only [α_lift]
        erw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom]
        erw [CategoryTheory.Functor.map_comp (X.map u.toLoc).toFunctor]
        erw [reassoc_of% (f₁.α_naturality u x)]
        have hU₁_nat : (U₁.v.naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (f₁.φ.hom.app T x))) ≫
            (X.map u.toLoc).toFunctor.map
              ((U₁.v.app ⟨T⟩).toFunctor.map (dIso (hψ₁ T x)).hom) =
            (U₁.v.app ⟨T'⟩).toFunctor.map
              (((ofAlgSpace U₁.V).toSchPseudofunctor.map u.toLoc).toFunctor.map
                (dIso (hψ₁ T x)).hom) ≫
            (U₁.v.naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (π₁.hom.app T (ψ.hom.app T x)))) :=
          ((U₁.v.naturality u.toLoc).hom.toNatTrans.naturality (dIso (hψ₁ T x)).hom).symm
        erw [Category.assoc, Category.assoc, hU₁_nat]
        repeat erw [Category.assoc]
        congr 1
        erw [← CategoryTheory.Functor.map_comp_assoc (U₁.v.app ⟨T'⟩).toFunctor,
          ← CategoryTheory.Functor.map_comp_assoc (U₁.v.app ⟨T'⟩).toFunctor,
          ← CategoryTheory.Functor.map_comp_assoc (U₁.v.app ⟨T'⟩).toFunctor]
        congr 2
        exact sd _ _)
    · refine EtaleSiteHom.ext_α (by ext1; exact pullback.lift_fst _ _ _) (fun T x => ?_)
      change ((EtaleSiteHom.ofComponents _ _ _).α T x).hom ≍ _
      rw [hα_ofComponents]
      dsimp only [Iso.trans_hom]
      erw [hq₁_α, Category.comp_id]
      change ((EtaleSiteHom.ofComponents _ _ _).α T x).hom ≍ _
      rw [hα_ofComponents]
      erw [Iso.trans_hom, Functor.mapIso_hom]
      exact hcomp_dIso T _ (s.fst.α T x).hom
    · refine EtaleSiteHom.ext_α (by ext1; exact pullback.lift_snd _ _ _) (fun T x => ?_)
      change ((EtaleSiteHom.ofComponents _ _ _).α T x).hom ≍ _
      rw [hα_ofComponents]
      dsimp only [Iso.trans_hom]
      change ((EtaleSiteHom.ofComponents _ _ _).α T x).hom ≫
          ((EtaleSiteHom.ofComponents _ _ _).α T _).hom ≍ _
      rw [hα_ofComponents, hα_ofComponents]
      dsimp only [α₂]
      erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
        Functor.mapIso_hom, Functor.mapIso_hom]
      have hsφ : s.fst.φ.hom ≫ φa = s.snd.φ.hom ≫ φb :=
        congrArg (fun g => (EtaleSiteHom.φ g).hom) s.condition
      have hψ₁ : s.fst.φ.hom.app T x =
          π₁.hom.app T ((pullback.lift s.fst.φ.hom s.snd.φ.hom hsφ).app T x) :=
        (ConcreteCategory.congr_hom
          (congrArg (fun (η : s.pt.V.obj ⟶ U₁.V.obj) => η.app T)
            (pullback.lift_fst s.fst.φ.hom s.snd.φ.hom hsφ)) x).symm
      have hψ₂ : s.snd.φ.hom.app T x =
          π₂.hom.app T ((pullback.lift s.fst.φ.hom s.snd.φ.hom hsφ).app T x) :=
        (ConcreteCategory.congr_hom
          (congrArg (fun (η : s.pt.V.obj ⟶ U₂.V.obj) => η.app T)
            (pullback.lift_snd s.fst.φ.hom s.snd.φ.hom hsφ)) x).symm
      have hsα : ((s.fst ≫ a).α T x).hom ≍ ((s.snd ≫ b).α T x).hom := by
        rw [s.condition]
      have hsα₁ : ((s.fst ≫ a).α T x).hom =
          (s.fst.α T x).hom ≫ (a.α T (s.fst.φ.hom.app T x)).hom := by
        change ((EtaleSiteHom.ofComponents _ _ _).α T x).hom = _
        rw [hα_ofComponents]; rfl
      have hsα₂ : ((s.snd ≫ b).α T x).hom =
          (s.snd.α T x).hom ≫ (b.α T (s.snd.φ.hom.app T x)).hom := by
        change ((EtaleSiteHom.ofComponents _ _ _).α T x).hom = _
        rw [hα_ofComponents]; rfl
      rw [hsα₁, hsα₂] at hsα
      have hcancel_α : ∀ {Z : X.obj ⟨T⟩}
          {u₁ q₁' : U₁.V.obj.obj T} (hu₁ : u₁ = q₁')
          {u₂ q₂' : U₂.V.obj.obj T} (hu₂ : u₂ = q₂')
          (hw : φa.app T q₁' = φb.app T q₂')
          (g₁ : Z ⟶ (U₁.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk u₁)))
          (g₂ : Z ⟶ (U₂.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk u₂)))
          (_ : g₁ ≫ (a.α T u₁).hom ≍ g₂ ≫ (b.α T u₂).hom),
          (g₁ ≫ (U₁.v.app ⟨T⟩).toFunctor.map (dIso hu₁).hom) ≫
            ((a.α T q₁').hom ≫ (W.v.app ⟨T⟩).toFunctor.map (dIso hw).hom ≫
              (b.α T q₂').inv) ≍ g₂ := by
        rintro Z u₁ q₁' rfl u₂ q₂' rfl hw g₁ g₂ hcomm
        rw [hmap_id, Category.comp_id]
        have haux : ∀ {w₁ w₂ : W.V.obj.obj T} (hw' : w₁ = w₂)
            (f₁ : Z ⟶ (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk w₁)))
            (β : (U₂.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk u₂)) ≅
              (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk w₂))),
            f₁ ≍ g₂ ≫ β.hom →
            f₁ ≫ (W.v.app ⟨T⟩).toFunctor.map (dIso hw').hom ≫ β.inv = g₂ := by
          rintro w₁ w₂ rfl f₁ β hf
          rw [hmap_id, Category.id_comp, eq_of_heq hf, Category.assoc,
            Iso.hom_inv_id, Category.comp_id]
        rw [← Category.assoc]
        exact heq_of_eq (haux hw (g₁ ≫ (a.α T u₁).hom) (b.α T u₂) hcomm)
      exact hcancel_α hψ₁ hψ₂ (hcond T _) (s.fst.α T x).hom (s.snd.α T x).hom hsα
    · refine EtaleSiteHom.ext_α (by
        ext1
        apply pullback.hom_ext
        · exact (congrArg (fun g => (EtaleSiteHom.φ g).hom) hm₁).trans
            (pullback.lift_fst _ _ _).symm
        · exact (congrArg (fun g => (EtaleSiteHom.φ g).hom) hm₂).trans
            (pullback.lift_snd _ _ _).symm) (fun T x => ?_)
      have hm₁_α : ((m ≫ q₁).α T x).hom ≍ (s.fst.α T x).hom := by
        rw [hm₁]
      have hm₁_α' : ((m ≫ q₁).α T x).hom = (m.α T x).hom := by
        change ((EtaleSiteHom.ofComponents _ _ _).α T x).hom = _
        rw [hα_ofComponents]
        dsimp only [Iso.trans_hom]
        erw [hq₁_α, Category.comp_id]
      rw [hm₁_α'] at hm₁_α
      change (m.α T x).hom ≍ ((EtaleSiteHom.ofComponents _ _ _).α T x).hom
      rw [hα_ofComponents]
      erw [Iso.trans_hom, Functor.mapIso_hom]
      exact hm₁_α.trans (hcomp_dIso T _ (s.fst.α T x).hom).symm
  let e : P ≅ Q := IsLimit.conePointUniqueUpToIso hLimit hQlim
  have he₁ : e.hom ≫ q₁ = p₁ :=
    IsLimit.conePointUniqueUpToIso_hom_comp hLimit hQlim WalkingCospan.left
  have he₂ : e.hom ≫ q₂ = p₂ :=
    IsLimit.conePointUniqueUpToIso_hom_comp hLimit hQlim WalkingCospan.right
  let eV : P.V.obj ≅ Q_presheaf :=
    { hom := (EtaleSiteHom.φ e.hom).hom
      inv := (EtaleSiteHom.φ e.inv).hom
      hom_inv_id := congrArg (fun f => (EtaleSiteHom.φ f).hom) e.hom_inv_id
      inv_hom_id := congrArg (fun f => (EtaleSiteHom.φ f).hom) e.inv_hom_id }
  have hp₁_eq : (EtaleSiteHom.φ p₁).hom = eV.hom ≫ π₁.hom := by
    rw [← he₁]; rfl
  have hp₂_eq : (EtaleSiteHom.φ p₂).hom = eV.hom ≫ π₂.hom := by
    rw [← he₂]; rfl
  exact hpull.of_iso eV.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [hp₁_eq]) (by simp [hp₂_eq]) (by simp [φa]) (by simp [φb])

end HodgeAtoms.Stack
