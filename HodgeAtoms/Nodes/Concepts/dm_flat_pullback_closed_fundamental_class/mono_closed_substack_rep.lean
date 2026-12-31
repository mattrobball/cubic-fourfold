module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Pulling back a representable étale (or surjective) chart `q₂ : h_{S₂} ⟶ C₂` along a
scheme monomorphism `i : S₁ ⟶ S₂` cutting out a closed substack `C₁ ≤ C₂` yields a
representable étale (respectively surjective) chart `q₁ : h_{S₁} ⟶ C₁`. -/
@[blueprint "dm_flat_pullback_closed_fundamental_class.mono_closed_substack_rep"]
theorem mono_closedSubstack_isRepresentableWith {G : StackInGroupoids.{u}}
    {C₁ C₂ : ClosedSubstack G} (hC : C₁ ≤ C₂)
    {S₁ S₂ : Scheme.{u}} (i : S₁ ⟶ S₂) [Mono i]
    (q₂ : StackInGroupoids.Hom (schemeStack S₂) C₂.toStack)
    (hIn : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack S₁).toSchPseudofunctor.obj b),
      let _ : C₂.objects.IsClosedUnderMapObj :=
        C₂.isClosedUnderMapObj
      C₁.objects.prop b ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp
        (q₂.vcomp C₂.objects.ι)).app b).toFunctor.obj w))
    (hFac : ∀ (S : Scheme.{u}) (h : S ⟶ S₂),
      C₁.objects.prop ⟨op S⟩ ((q₂.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S₂)) from ⟨⟨h⟩⟩)).obj ↔
        ∃ w : S ⟶ S₁, w ≫ i = h) :
    let _ : C₂.objects.IsClosedUnderMapObj :=
      C₂.isClosedUnderMapObj
    let q₁ : StackInGroupoids.Hom (schemeStack S₁) C₁.toStack :=
      C₁.lift ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp
        (q₂.vcomp C₂.objects.ι)) hIn
    (IsRepresentableWith (HoldsViaSome @Etale) q₂ →
      IsRepresentableWith (HoldsViaSome @Etale) q₁) ∧
    (IsRepresentableWith (HoldsViaSome @Surjective) q₂ →
      IsRepresentableWith (HoldsViaSome @Surjective) q₁) := by
  classical
  let P₁ : G.toSchPseudofunctor.ObjectProperty := C₁.objects
  let P₂ : G.toSchPseudofunctor.ObjectProperty := C₂.objects
  let _ : P₂.IsClosedUnderMapObj := C₂.isClosedUnderMapObj
  let _ : P₁.IsClosedUnderMapObj := C₁.isClosedUnderMapObj
  let _ : P₁.IsClosedUnderIsomorphisms := C₁.isClosedUnderIsomorphisms
  let q₁ : StackInGroupoids.Hom (schemeStack S₁) C₁.toStack :=
    C₁.lift ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp (q₂.vcomp P₂.ι)) hIn
  have hDiscreteEq : ∀ {A B : Scheme.{u}}
      {x y : (schemeStack A).toSchPseudofunctor.obj ⟨op B⟩},
      (x ⟶ y) → x = y := by
    intro A B x y k
    have hpt : pt (yoneda.obj A) x = pt (yoneda.obj A) y := hom_eq (yoneda.obj A) k
    cases x with | up x => cases y with | up y =>
    cases x with | mk x => cases y with | mk y =>
    exact congrArg (fun z => ULift.up (Discrete.mk z)) hpt
  have hDiscreteHomSub : ∀ {A B : Scheme.{u}}
      {x y : (schemeStack A).toSchPseudofunctor.obj ⟨op B⟩} (k₁ k₂ : x ⟶ y), k₁ = k₂ := by
    intro A B x y k₁ k₂
    cases k₁
    cases k₂
    congr
  have hTransport : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) C₁.toStack)
      (R : SpaceRep q₂ (C₂.lift (t.vcomp P₁.ι)
        (fun S w => hC S _ ((t.app S).toFunctor.obj w).property))),
        ∃ R' : SpaceRep q₁ t,
          (HoldsViaSome @Etale R.toBase → HoldsViaSome @Etale R'.toBase) ∧
          (HoldsViaSome @Surjective R.toBase → HoldsViaSome @Surjective R'.toBase) := by
    intro T t R
    let t₂ : StackInGroupoids.Hom (schemeStack T) C₂.toStack :=
      C₂.lift (t.vcomp P₁.ι) (fun S w => hC S _ ((t.app S).toFunctor.obj w).property)
    have hLift (b : Scheme.{u}ᵒᵖ)
        (z : CategoricalPullback (q₂.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor) :
        ∃ w : b.unop ⟶ S₁, w ≫ i = pt (yoneda.obj S₂) z.fst := by
      apply (hFac b.unop (pt (yoneda.obj S₂) z.fst)).mp
      have _ := C₁.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨b⟩
      have hfst : z.fst = (show ULift.{u + 1} (Discrete (b.unop ⟶ S₂)) from
          ⟨⟨pt (yoneda.obj S₂) z.fst⟩⟩) := by
        rcases z.fst with ⟨⟨_⟩⟩; rfl
      rw [← hfst]
      exact (P₁.prop ⟨b⟩).prop_of_iso ((ObjectProperty.ι (P₂.prop ⟨b⟩)).mapIso z.iso.symm)
        ((t.app ⟨b⟩).toFunctor.obj z.snd).property
    let liftHom (b : Scheme.{u}ᵒᵖ)
        (z : CategoricalPullback (q₂.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor) :
        b.unop ⟶ S₁ := (hLift b z).choose
    have hLiftSpec (b : Scheme.{u}ᵒᵖ)
        (z : CategoricalPullback (q₂.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor) :
        liftHom b z ≫ i = pt (yoneda.obj S₂) z.fst := (hLift b z).choose_spec
    have hLiftObj (b : Scheme.{u}ᵒᵖ)
        (z : CategoricalPullback (q₂.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor) :
        ((q₁.app ⟨b⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (b.unop ⟶ S₁)) from ⟨⟨liftHom b z⟩⟩)).obj =
        ((q₂.app ⟨b⟩).toFunctor.obj z.fst).obj := by
      change ((q₂.app ⟨b⟩).toFunctor.obj ⟨⟨liftHom b z ≫ i⟩⟩).obj = _
      rw [hLiftSpec b z]
      rcases z.fst with ⟨⟨_⟩⟩; rfl
    have hMapEqToHom : ∀ {b : Scheme.{u}ᵒᵖ} {xf : (schemeStack S₂).toSchPseudofunctor.obj ⟨b⟩}
        {u₁ u₂ : b.unop ⟶ S₁} (hu : u₁ = u₂)
        (hO₁ : ((q₁.app ⟨b⟩).toFunctor.obj
          (show (schemeStack S₁).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨u₁⟩⟩)).obj =
          ((q₂.app ⟨b⟩).toFunctor.obj xf).obj)
        (hO₂ : ((q₁.app ⟨b⟩).toFunctor.obj
          (show (schemeStack S₁).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨u₂⟩⟩)).obj =
          ((q₂.app ⟨b⟩).toFunctor.obj xf).obj),
        ((q₁.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z : b.unop ⟶ S₁ =>
          (show (schemeStack S₁).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨z⟩⟩)) hu))).hom ≫
          (eqToIso hO₂).hom =
        (eqToIso hO₁).hom := by
      rintro b xf u₁ _ rfl hO₁ hO₂
      rw [eqToHom_refl, (q₁.app ⟨b⟩).toFunctor.map_id]
      change 𝟙 _ ≫ (eqToIso hO₂).hom = (eqToIso hO₁).hom
      simp
    let cmp (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (q₂.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (q₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun z =>
          { fst := show ULift.{u + 1} (Discrete (b.unop ⟶ S₁)) from ⟨⟨liftHom b z⟩⟩
            snd := z.snd
            iso := ObjectProperty.isoMk (P₁.prop ⟨b⟩)
              (eqToIso (hLiftObj b z) ≪≫ (ObjectProperty.ι (P₂.prop ⟨b⟩)).mapIso z.iso) }
        map := fun {x y} m =>
          have hfstEq : x.fst = y.fst := hDiscreteEq m.fst
          have hliftEq : liftHom b x = liftHom b y := by
            apply (cancel_mono i).1
            rw [hLiftSpec, hLiftSpec, hfstEq]
          { fst := eqToHom (congrArg (fun z : b.unop ⟶ S₁ =>
              (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S₁)))) hliftEq)
            snd := m.snd
            w := by
              have hsndEq : x.snd = y.snd := hDiscreteEq m.snd
              cases x with | mk xf xs xi =>
              cases y with | mk yf ys yi =>
              dsimp only at hfstEq hsndEq
              subst hfstEq; subst hsndEq
              have hmf : m.fst = 𝟙 xf := hDiscreteHomSub _ _
              have hms : m.snd = 𝟙 xs := hDiscreteHomSub _ _
              have hw := congrArg InducedCategory.Hom.hom m.w
              rw [hmf, hms, (q₂.app ⟨b⟩).toFunctor.map_id, (t₂.app ⟨b⟩).toFunctor.map_id] at hw
              have hxi : xi.hom.hom = yi.hom.hom := by
                change 𝟙 _ ≫ yi.hom.hom = xi.hom.hom ≫ 𝟙 _ at hw
                simpa using hw.symm
              apply ObjectProperty.hom_ext
              change ((q₁.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z : b.unop ⟶ S₁ =>
                  (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S₁)))) hliftEq))).hom ≫
                  ((eqToIso (hLiftObj b ⟨xf, xs, yi⟩)).hom ≫ yi.hom.hom) =
                ((eqToIso (hLiftObj b ⟨xf, xs, xi⟩)).hom ≫ xi.hom.hom) ≫
                  ((t.app ⟨b⟩).toFunctor.map m.snd).hom
              rw [hms, (t.app ⟨b⟩).toFunctor.map_id, ← hxi, ← Category.assoc,
                hMapEqToHom hliftEq (hLiftObj b ⟨xf, xs, xi⟩) (hLiftObj b ⟨xf, xs, yi⟩)]
              change (eqToIso _).hom ≫ xi.hom.hom = ((eqToIso _).hom ≫ xi.hom.hom) ≫ 𝟙 _
              simp }
        map_id := fun _ => CategoricalPullback.hom_ext (hDiscreteHomSub _ _) (hDiscreteHomSub _ _)
        map_comp := fun _ _ =>
          CategoricalPullback.hom_ext (hDiscreteHomSub _ _) (hDiscreteHomSub _ _) }
    have hCmpEquiv : ∀ b, (cmp b).IsEquivalence := fun b => by
      have _ : (cmp b).Full := ⟨by
        intro x y m
        have hfstV : liftHom b x = liftHom b y := by
          have h := hDiscreteEq m.fst
          exact congrArg (fun z => z.down.as) h
        have hfstZ : x.fst = y.fst := by
          have h1 : pt (yoneda.obj S₂) x.fst = pt (yoneda.obj S₂) y.fst := by
            rw [← hLiftSpec b x, ← hLiftSpec b y, hfstV]
          rcases hx : x.fst with ⟨⟨a₁⟩⟩; rcases hy : y.fst with ⟨⟨a₂⟩⟩
          rw [hx, hy] at h1
          exact congrArg (fun z : b.unop ⟶ S₂ => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S₂)))) h1
        have hsndEq : x.snd = y.snd := hDiscreteEq m.snd
        cases x with | mk xf xs xi =>
        cases y with | mk yf ys yi =>
        dsimp only at hfstZ hsndEq
        subst hfstZ; subst hsndEq
        have hms : m.snd = 𝟙 xs := hDiscreteHomSub _ _
        have hmf : m.fst = eqToHom (congrArg (fun z : b.unop ⟶ S₁ =>
            (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S₁)))) hfstV) := hDiscreteHomSub _ _
        have hw := congrArg InducedCategory.Hom.hom m.w
        rw [hms, hmf, (t.app ⟨b⟩).toFunctor.map_id] at hw
        have hxi : xi.hom.hom = yi.hom.hom := by
          change ((q₁.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun z : b.unop ⟶ S₁ =>
              (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S₁)))) hfstV))).hom ≫
              ((eqToIso (hLiftObj b ⟨xf, xs, yi⟩)).hom ≫ yi.hom.hom) =
            ((eqToIso (hLiftObj b ⟨xf, xs, xi⟩)).hom ≫ xi.hom.hom) ≫ 𝟙 _ at hw
          rw [← Category.assoc,
            hMapEqToHom hfstV (hLiftObj b ⟨xf, xs, xi⟩) (hLiftObj b ⟨xf, xs, yi⟩),
            Category.comp_id] at hw
          exact (cancel_epi (eqToIso (hLiftObj b ⟨xf, xs, xi⟩)).hom).1 hw.symm
        let pre : CategoricalPullback.mk xf xs xi ⟶ CategoricalPullback.mk xf xs yi :=
          ⟨𝟙 xf, 𝟙 xs, by
            apply ObjectProperty.hom_ext
            change ((q₂.app ⟨b⟩).toFunctor.map (𝟙 xf)).hom ≫ yi.hom.hom =
              xi.hom.hom ≫ ((t₂.app ⟨b⟩).toFunctor.map (𝟙 xs)).hom
            rw [(q₂.app ⟨b⟩).toFunctor.map_id, (t₂.app ⟨b⟩).toFunctor.map_id]
            change 𝟙 _ ≫ yi.hom.hom = xi.hom.hom ≫ 𝟙 _
            simpa using hxi.symm⟩
        refine ⟨pre, CategoricalPullback.hom_ext (hDiscreteHomSub _ _) (hDiscreteHomSub _ _)⟩⟩
      have _ : (cmp b).Faithful := ⟨by
        intro _ _ _ _ _
        exact CategoricalPullback.hom_ext (hDiscreteHomSub _ _) (hDiscreteHomSub _ _)⟩
      have _ : (cmp b).EssSurj := ⟨by
        intro z
        rcases z with ⟨⟨⟨w⟩⟩, zs, zi⟩
        let x : CategoricalPullback (q₂.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
          ⟨⟨⟨w ≫ i⟩⟩, zs, ObjectProperty.isoMk (P₂.prop ⟨b⟩)
            ((ObjectProperty.ι (P₁.prop ⟨b⟩)).mapIso zi)⟩
        have hlw : liftHom b x = w := by
          apply (cancel_mono i).1
          exact hLiftSpec b x
        let hfstIso : ((cmp b).obj x).fst ≅ ⟨⟨w⟩⟩ :=
          eqToIso (congrArg (fun z : b.unop ⟶ S₁ =>
            (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S₁)))) hlw)
        refine ⟨x, ⟨CategoricalPullback.mkIso hfstIso (Iso.refl zs) ?_⟩⟩
        apply ObjectProperty.hom_ext
        change ((q₁.app ⟨b⟩).toFunctor.map hfstIso.hom).hom ≫ zi.hom.hom =
          ((eqToIso (hLiftObj b x)).hom ≫ zi.hom.hom) ≫ ((t.app ⟨b⟩).toFunctor.map (𝟙 zs)).hom
        rw [(t.app ⟨b⟩).toFunctor.map_id]
        have hmap : ((q₁.app ⟨b⟩).toFunctor.map hfstIso.hom).hom =
            (eqToIso (hLiftObj b x)).hom := by
          have h1 := hMapEqToHom (xf := (⟨⟨w ≫ i⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S₂))))
            hlw (hLiftObj b x) rfl
          change ((q₁.app ⟨b⟩).toFunctor.map hfstIso.hom).hom ≫ 𝟙 _ =
            (eqToIso (hLiftObj b x)).hom at h1
          simpa using h1
        rw [hmap]
        change (eqToIso _).hom ≫ zi.hom.hom = ((eqToIso _).hom ≫ zi.hom.hom) ≫ 𝟙 _
        simp⟩
      exact {}
    have hCmpNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (a : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₂ t₂ a ⋙ cmp b' ≅ cmp b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₁ t a := by
      intro b b' a
      have hLiftNat : ∀ z, liftHom b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₂ t₂ a).obj z) =
          a.unop ≫ liftHom b z := by
        intro z
        apply (cancel_mono i).1
        rw [hLiftSpec, Category.assoc, hLiftSpec]
        rfl
      have hq₁_nat : ∀ (w : b.unop ⟶ S₁),
          ((Cat.Hom.toNatIso (q₁.naturality a.toLoc)).hom.app
            (show ULift.{u + 1} (Discrete (b.unop ⟶ S₁)) from ⟨⟨w⟩⟩)).hom =
          ((Cat.Hom.toNatIso (q₂.naturality a.toLoc)).hom.app
            (show ULift.{u + 1} (Discrete (b.unop ⟶ S₂)) from ⟨⟨w ≫ i⟩⟩)).hom := by
        intro w
        change ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp
            (q₂.vcomp P₂.ι)).naturality a.toLoc).hom.toNatTrans.app ⟨⟨w⟩⟩) =
          (((q₂.naturality a.toLoc).hom.toNatTrans.app ⟨⟨w ≫ i⟩⟩).hom)
        simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
          Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
          Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
        change 𝟙 _ ≫ (((q₂.app ⟨b'⟩).toFunctor.map (𝟙 _)).hom ≫
            𝟙 _ ≫ (𝟙 _ ≫ ((q₂.naturality a.toLoc).hom.toNatTrans.app ⟨⟨w ≫ i⟩⟩).hom ≫
            𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) = _
        rw [(q₂.app ⟨b'⟩).toFunctor.map_id]
        change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ ((q₂.naturality a.toLoc).hom.toNatTrans.app ⟨⟨w ≫ i⟩⟩).hom ≫
          𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) = _
        simp
      have ht₂_nat : ∀ (s : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
          ((Cat.Hom.toNatIso (t₂.naturality a.toLoc)).inv.app s).hom =
          ((Cat.Hom.toNatIso (t.naturality a.toLoc)).inv.app s).hom := by
        intro s
        change (((t.vcomp P₁.ι).naturality a.toLoc).inv.toNatTrans.app s) =
          (((t.naturality a.toLoc).inv.toNatTrans.app s).hom)
        simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
          Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
          Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax,
          Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerRightIso_inv,
          Bicategory.whiskerLeftIso_inv, Cat.Hom.toNatTrans_comp,
          Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
          NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
        change ((((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ ((t.naturality a.toLoc).inv.toNatTrans.app s).hom) ≫ 𝟙 _) = _
        simp
      have hStepNat : ∀ {zf : b.unop ⟶ S₂} {u : b.unop ⟶ S₁} {u' : b'.unop ⟶ S₁}
          (hu : u ≫ i = zf) (hu' : u' = a.unop ≫ u)
          (hO : ((q₁.app ⟨b⟩).toFunctor.obj
            (show (schemeStack S₁).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨u⟩⟩)).obj =
            ((q₂.app ⟨b⟩).toFunctor.obj
              (show (schemeStack S₂).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨zf⟩⟩)).obj)
          (hO' : ((q₁.app ⟨b'⟩).toFunctor.obj
            (show (schemeStack S₁).toSchPseudofunctor.obj ⟨b'⟩ from ⟨⟨u'⟩⟩)).obj =
            ((q₂.app ⟨b'⟩).toFunctor.obj
              (show (schemeStack S₂).toSchPseudofunctor.obj ⟨b'⟩ from ⟨⟨a.unop ≫ zf⟩⟩)).obj),
          ((q₁.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z : b'.unop ⟶ S₁ =>
              (show (schemeStack S₁).toSchPseudofunctor.obj ⟨b'⟩ from ⟨⟨z⟩⟩)) hu'))).hom ≫
            ((Cat.Hom.toNatIso (q₂.naturality a.toLoc)).hom.app
              (show (schemeStack S₂).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨u ≫ i⟩⟩)).hom ≫
            (G.toSchPseudofunctor.map a.toLoc).toFunctor.map (eqToIso hO).hom =
          (eqToIso hO').hom ≫
            ((Cat.Hom.toNatIso (q₂.naturality a.toLoc)).hom.app
              (show (schemeStack S₂).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨zf⟩⟩)).hom := by
        rintro zf u _ rfl rfl hO hO'
        rw [eqToHom_refl, (q₁.app ⟨b'⟩).toFunctor.map_id]
        have h1 : InducedCategory.Hom.hom (𝟙 ((q₁.app ⟨b'⟩).toFunctor.obj
            (show (schemeStack S₁).toSchPseudofunctor.obj ⟨b'⟩ from ⟨⟨a.unop ≫ u⟩⟩))) = 𝟙 _ := rfl
        have h2 : (eqToIso hO).hom = 𝟙 _ := by
          change eqToHom hO = 𝟙 _
          exact eqToHom_refl _ rfl
        have h3 : (eqToIso hO').hom = 𝟙 _ := by
          change eqToHom hO' = 𝟙 _
          exact eqToHom_refl _ rfl
        rw [h1, h2, h3]
        erw [(G.toSchPseudofunctor.map a.toLoc).toFunctor.map_id, Category.comp_id]
        rfl
      refine NatIso.ofComponents (fun z => CategoricalPullback.mkIso
        (eqToIso (congrArg (fun w : b'.unop ⟶ S₁ =>
          (show (schemeStack S₁).toSchPseudofunctor.obj ⟨b'⟩ from ⟨⟨w⟩⟩)) (hLiftNat z)))
        (Iso.refl _) (by
          apply ObjectProperty.hom_ext
          have hL1 := congrArg InducedCategory.Hom.hom (twoFibreProduct_map_obj_iso_hom.{u, u + 1} q₂ t₂ a z)
          have hL2 := congrArg InducedCategory.Hom.hom
            (twoFibreProduct_map_obj_iso_hom.{u, u + 1} q₁ t a ((cmp b).obj z))
          simp only [Functor.comp_obj, Iso.refl_hom]
          erw [(t.app ⟨b'⟩).toFunctor.map_id, Category.comp_id]
          have hStep : ((q₁.app ⟨b'⟩).toFunctor.map (eqToIso (congrArg (fun w : b'.unop ⟶ S₁ =>
                (show (schemeStack S₁).toSchPseudofunctor.obj ⟨b'⟩ from ⟨⟨w⟩⟩))
                  (hLiftNat z))).hom).hom ≫
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} q₁ t).map a.toLoc).toFunctor.obj ((cmp b).obj z)).iso.hom.hom =
            (eqToIso (hLiftObj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₂ t₂ a).obj z))).hom ≫
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} q₂ t₂).map a.toLoc).toFunctor.obj z).iso.hom.hom := by
            rw [hL1, hL2]
            change ((q₁.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun w : b'.unop ⟶ S₁ =>
                  (show (schemeStack S₁).toSchPseudofunctor.obj ⟨b'⟩ from ⟨⟨w⟩⟩))
                    (hLiftNat z)))).hom ≫
                ((Cat.Hom.toNatIso (q₁.naturality a.toLoc)).hom.app
                  (show (schemeStack S₁).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨liftHom b z⟩⟩)).hom ≫
                (G.toSchPseudofunctor.map a.toLoc).toFunctor.map
                  ((eqToIso (hLiftObj b z)).hom ≫ z.iso.hom.hom) ≫
                ((Cat.Hom.toNatIso (t.naturality a.toLoc)).inv.app z.snd).hom =
              (eqToIso (hLiftObj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₂ t₂ a).obj z))).hom ≫
                ((Cat.Hom.toNatIso (q₂.naturality a.toLoc)).hom.app z.fst).hom ≫
                (G.toSchPseudofunctor.map a.toLoc).toFunctor.map z.iso.hom.hom ≫
                ((Cat.Hom.toNatIso (t₂.naturality a.toLoc)).inv.app z.snd).hom
            rw [hq₁_nat (liftHom b z), ht₂_nat z.snd,
              (G.toSchPseudofunctor.map a.toLoc).toFunctor.map_comp]
            rcases z with ⟨⟨⟨zf⟩⟩, zs, zi⟩
            dsimp only
            have hs := hStepNat (hLiftSpec b ⟨⟨⟨zf⟩⟩, zs, zi⟩) (hLiftNat ⟨⟨⟨zf⟩⟩, zs, zi⟩)
              (hLiftObj b ⟨⟨⟨zf⟩⟩, zs, zi⟩)
              (hLiftObj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₂ t₂ a).obj ⟨⟨⟨zf⟩⟩, zs, zi⟩))
            have hAssoc5 : ∀ {X₁ X₂ X₃ X₄ X₅ X₆ Y₃ : G.toSchPseudofunctor.obj ⟨b'⟩}
                (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₄) (f₄ : X₄ ⟶ X₅) (f₅ : X₅ ⟶ X₆)
                (g₁ : X₁ ⟶ Y₃) (g₂ : Y₃ ⟶ X₄),
                f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂ →
                f₁ ≫ f₂ ≫ (f₃ ≫ f₄) ≫ f₅ = g₁ ≫ g₂ ≫ f₄ ≫ f₅ := by
              intro _ _ _ _ _ _ _ f₁ f₂ f₃ f₄ f₅ g₁ g₂ h
              calc f₁ ≫ f₂ ≫ (f₃ ≫ f₄) ≫ f₅
                  = (f₁ ≫ f₂ ≫ f₃) ≫ f₄ ≫ f₅ := by simp only [Category.assoc]
                _ = (g₁ ≫ g₂) ≫ f₄ ≫ f₅ := by rw [h]
                _ = g₁ ≫ g₂ ≫ f₄ ≫ f₅ := by simp only [Category.assoc]
            exact hAssoc5 _ _ _ _ _ _ _ hs
          exact hStep)) (fun _ =>
        CategoricalPullback.hom_ext (hDiscreteHomSub _ _) (hDiscreteHomSub _ _))
    let R' : SpaceRep q₁ t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ cmp b
        isEquivalence := fun b =>
          @Functor.isEquivalence_trans _ _ _ _ _ _ (R.equiv b) (cmp b)
            (R.isEquivalence b) (hCmpEquiv b)
        naturality := fun {b b'} a =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality a) (cmp b') ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b) (hCmpNat a) ≪≫
            (Functor.associator _ _ _).symm }
    have hBase : R'.toBase = R.toBase := by
      ext b x; rfl
    exact ⟨R', fun h => hBase.symm ▸ h, fun h => hBase.symm ▸ h⟩
  constructor
  · intro hE
    refine ⟨(schemeStack S₁).isGroupoid, C₁.toStack.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hE.2.2 T (C₂.lift (t.vcomp P₁.ι)
      (fun S w => hC S _ ((t.app S).toFunctor.obj w).property))
    obtain ⟨R', hE', _⟩ := hTransport T t R
    exact ⟨R', hE' hR⟩
  · intro hS
    refine ⟨(schemeStack S₁).isGroupoid, C₁.toStack.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hS.2.2 T (C₂.lift (t.vcomp P₁.ι)
      (fun S w => hC S _ ((t.app S).toFunctor.obj w).property))
    obtain ⟨R', _, hS'⟩ := hTransport T t R
    exact ⟨R', hS' hR⟩

end HodgeAtoms.Stack
