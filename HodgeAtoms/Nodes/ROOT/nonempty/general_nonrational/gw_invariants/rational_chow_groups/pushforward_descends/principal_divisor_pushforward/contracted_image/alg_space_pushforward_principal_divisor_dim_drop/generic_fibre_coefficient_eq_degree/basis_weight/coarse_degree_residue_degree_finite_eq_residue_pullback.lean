module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_fst_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private lemma vcomp_ι_naturality_app {S Y : StackInGroupoids.{u}} (W : ClosedSubstack S)
    [W.objects.IsClosedUnderMapObj] (p : StackInGroupoids.Hom S Y)
    {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (x : (W.objects.prop ⟨b⟩).FullSubcategory) :
    ((Cat.Hom.toNatIso ((Pseudofunctor.StrongTrans.vcomp W.objects.ι p).naturality w.toLoc)).app x).hom =
      ((Cat.Hom.toNatIso (p.naturality w.toLoc)).app x.obj).hom := by
  change 𝟙 _ ≫ (p.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫
    ((Cat.Hom.toNatIso (p.naturality w.toLoc)).app x.obj).hom ≫ 𝟙 _ = _
  simp

private lemma hW_prop_of_iso {S : StackInGroupoids.{u}} (W : ClosedSubstack S)
    {b : Scheme.{u}ᵒᵖ} {x y : S.toSchPseudofunctor.obj ⟨b⟩}
    (iso : x ≅ y) (hx : W.objects.prop ⟨b⟩ x) : W.objects.prop ⟨b⟩ y :=
  (W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨b⟩).of_iso iso hx

private theorem closedSubstackSpaceRep_isEquiv
    {S Y : StackInGroupoids.{u}} (W : ClosedSubstack S)
    [W.objects.IsClosedUnderMapObj]
    (p : StackInGroupoids.Hom S Y)
    {B₀ : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack B₀) Y)
    (R : SpaceRep p t) (F : Scheme.{u}) (e : yoneda.obj F ≅ R.space)
    (T : Scheme.{u}) (ιT : T ⟶ F) [AlgebraicGeometry.IsClosedImmersion ιT]
    (hmem : ∀ (Z : Scheme.{u}) (u : Z ⟶ F),
      (∃ v : Z ⟶ T, v ≫ ιT = u) ↔
        W.objects.prop ⟨op Z⟩
          ((S.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
            (R.objOf (e.hom.app (op F) (𝟙 F))).fst))
    (objAt : ∀ (b : Scheme.{u}ᵒᵖ), (b.unop ⟶ T) →
      CategoricalPullback ((Pseudofunctor.StrongTrans.vcomp W.objects.ι p).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor)
    (hobj_fst : ∀ b v, (objAt b v).fst.obj = (R.objOf (e.hom.app b (v ≫ ιT))).fst)
    (hobj_snd : ∀ b v, (objAt b v).snd = (R.objOf (e.hom.app b (v ≫ ιT))).snd)
    (hobj_iso : ∀ b v, HEq (objAt b v).iso (R.objOf (e.hom.app b (v ≫ ιT))).iso)
    (b : Scheme.{u}ᵒᵖ) :
    ({ obj := fun v : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ => objAt b v.down.as
       map := fun {_ _} k => eqToHom (congrArg (objAt b) (Discrete.eq_of_hom k))
       map_id := fun _ => rfl
       map_comp := fun _ _ => (eqToHom_trans _ _).symm } :
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ ⥤
      CategoricalPullback ((Pseudofunctor.StrongTrans.vcomp W.objects.ι p).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor).IsEquivalence := by
  let forget : CategoricalPullback ((Pseudofunctor.StrongTrans.vcomp W.objects.ι p).app ⟨b⟩).toFunctor
      (t.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun d => ⟨d.fst.obj, d.snd, d.iso⟩
      map := fun f => ⟨f.fst.hom, f.snd, f.w⟩ }
  have hobj_eq : ∀ v, forget.obj (objAt b v) = R.objOf (e.hom.app b (v ≫ ιT)) := by
    intro v
    have hf : (forget.obj (objAt b v)).fst = (R.objOf (e.hom.app b (v ≫ ιT))).fst := hobj_fst b v
    have hs : (forget.obj (objAt b v)).snd = (R.objOf (e.hom.app b (v ≫ ιT))).snd := hobj_snd b v
    have hi : HEq (forget.obj (objAt b v)).iso (R.objOf (e.hom.app b (v ≫ ιT))).iso := hobj_iso b v
    generalize forget.obj (objAt b v) = x at hf hs hi ⊢
    generalize R.objOf (e.hom.app b (v ≫ ιT)) = y at hf hs hi ⊢
    cases x; cases y; dsimp at hf hs hi; subst hf hs; cases hi; rfl
  have hpb_sub : ∀ (d₁ d₂ : CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Subsingleton (d₁ ⟶ d₂) := by
    intro d₁ d₂
    let : (R.equiv b).IsEquivalence := R.isEquivalence b
    exact Function.Injective.subsingleton (R.equiv b).asEquivalence.inverse.map_injective
  refine
    { faithful := ⟨fun _ => Discrete.hom_eq⟩
      full := ⟨fun {v₁ v₂} k => ?_⟩
      essSurj := ⟨fun d => ?_⟩ }
  · have heq : v₁.down.as = v₂.down.as := by
      have : (R.equiv b).IsEquivalence := R.isEquivalence b
      let : IsGroupoid (S.toSchPseudofunctor.obj ⟨b⟩) := S.isGroupoid b.unop
      let : IsGroupoid ((schemeStack B₀).toSchPseudofunctor.obj ⟨b⟩) :=
        (schemeStack B₀).isGroupoid b.unop
      have hk_iso : IsIso (forget.map k) := inferInstance
      have h1 : R.pointOf (forget.obj (objAt b v₁.down.as)) =
          R.pointOf (forget.obj (objAt b v₂.down.as)) :=
        (R.pointOf_eq_iff).mpr ⟨asIso (forget.map k)⟩
      rw [hobj_eq, hobj_eq, R.pointOf_objOf, R.pointOf_objOf] at h1
      have h3 : v₁.down.as ≫ ιT = v₂.down.as ≫ ιT := by
        have := congrArg (e.inv.app b) h1
        simpa using this
      exact (cancel_mono ιT).mp h3
    refine ⟨Discrete.eqToHom heq, ?_⟩
    have := hpb_sub (forget.obj (objAt b v₁.down.as)) (forget.obj (objAt b v₂.down.as))
    have hsub : forget.map (eqToHom (congrArg (objAt b) (Discrete.eq_of_hom (Discrete.eqToHom heq)))) =
        forget.map k := Subsingleton.elim _ _
    exact CategoricalPullback.Hom.ext
      (ObjectProperty.hom_ext _ (by simpa [forget] using congrArg CategoricalPullback.Hom.fst hsub))
      (by simpa [forget] using congrArg CategoricalPullback.Hom.snd hsub)
  · let c := forget.obj d
    let u : b.unop ⟶ F := e.inv.app b (R.pointOf c)
    have hu_eq : e.hom.app b u = R.pointOf c := by simp [u]
    have hc_iso : Nonempty (R.objOf (e.hom.app b u) ≅ c) := by
      rw [hu_eq]
      exact (R.pointOf_eq_iff).mp (R.pointOf_objOf _)
    let fiso : (R.objOf (e.hom.app b u)).fst ≅ d.fst.obj :=
      { hom := hc_iso.some.hom.fst, inv := hc_iso.some.inv.fst,
        hom_inv_id := congrArg CategoricalPullback.Hom.fst hc_iso.some.hom_inv_id,
        inv_hom_id := congrArg CategoricalPullback.Hom.fst hc_iso.some.inv_hom_id }
    have hW_u := hW_prop_of_iso W (fiso.symm ≪≫ (R.objOf_fst_pullback_iso e u).some) d.fst.property
    obtain ⟨v, hv⟩ := (hmem b.unop u).mpr hW_u
    refine ⟨ULift.up (Discrete.mk v), ?_⟩
    let iso : forget.obj (objAt b v) ≅ c :=
      eqToIso ((hobj_eq v).trans (congrArg (fun x => R.objOf (e.hom.app b x)) hv)) ≪≫ hc_iso.some
    have hhi_fst : iso.hom.fst ≫ iso.inv.fst = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.fst iso.hom_inv_id
    have hhi_snd : iso.hom.snd ≫ iso.inv.snd = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.snd iso.hom_inv_id
    have hih_fst : iso.inv.fst ≫ iso.hom.fst = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.fst iso.inv_hom_id
    have hih_snd : iso.inv.snd ≫ iso.hom.snd = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.snd iso.inv_hom_id
    exact ⟨{ hom := ⟨ObjectProperty.homMk iso.hom.fst, iso.hom.snd, iso.hom.w⟩
             inv := ⟨ObjectProperty.homMk iso.inv.fst, iso.inv.snd, iso.inv.w⟩
             hom_inv_id := CategoricalPullback.Hom.ext (ObjectProperty.hom_ext _ hhi_fst) hhi_snd
             inv_hom_id := CategoricalPullback.Hom.ext (ObjectProperty.hom_ext _ hih_fst) hih_snd }⟩

private def closedSubstackSpaceRep_natIso
    {S Y : StackInGroupoids.{u}} (W : ClosedSubstack S)
    [W.objects.IsClosedUnderMapObj]
    (p : StackInGroupoids.Hom S Y)
    {B₀ : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack B₀) Y)
    (R : SpaceRep p t) (F : Scheme.{u}) (e : yoneda.obj F ≅ R.space)
    (T : Scheme.{u}) (ιT : T ⟶ F)
    (objAt : ∀ (b : Scheme.{u}ᵒᵖ), (b.unop ⟶ T) →
      CategoricalPullback ((Pseudofunctor.StrongTrans.vcomp W.objects.ι p).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor)
    (hobj_fst : ∀ b v, (objAt b v).fst.obj = (R.objOf (e.hom.app b (v ≫ ιT))).fst)
    (hobj_snd : ∀ b v, (objAt b v).snd = (R.objOf (e.hom.app b (v ≫ ιT))).snd)
    (hobj_iso : ∀ b v, HEq (objAt b v).iso (R.objOf (e.hom.app b (v ≫ ιT))).iso)
    {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') :
    let E : ∀ c : Scheme.{u}ᵒᵖ, (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨c⟩ ⥤
        CategoricalPullback ((Pseudofunctor.StrongTrans.vcomp W.objects.ι p).app ⟨c⟩).toFunctor
          (t.app ⟨c⟩).toFunctor := fun c =>
      { obj := fun v => objAt c v.down.as
        map := fun {_ _} k => eqToHom (congrArg (objAt c) (Discrete.eq_of_hom k))
        map_id := fun _ => rfl
        map_comp := fun _ _ => (eqToHom_trans _ _).symm }
    ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map w.toLoc).toFunctor ⋙ E b' ≅
      E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
        (Pseudofunctor.StrongTrans.vcomp W.objects.ι p) t w := by
  intro E
  have hι_nat := vcomp_ι_naturality_app W p w
  have hobj_eq : ∀ c v,
      (⟨(objAt c v).fst.obj, (objAt c v).snd, (objAt c v).iso⟩ :
        CategoricalPullback (p.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor) =
      R.objOf (e.hom.app c (v ≫ ιT)) := by
    intro c v
    have hf : (objAt c v).fst.obj = (R.objOf (e.hom.app c (v ≫ ιT))).fst := hobj_fst c v
    have hs : (objAt c v).snd = (R.objOf (e.hom.app c (v ≫ ιT))).snd := hobj_snd c v
    have hi : HEq (objAt c v).iso (R.objOf (e.hom.app c (v ≫ ιT))).iso := hobj_iso c v
    have hEq := congrArg id (show (⟨(objAt c v).fst.obj, (objAt c v).snd, (objAt c v).iso⟩ :
        CategoricalPullback (p.app ⟨c⟩).toFunctor (t.app ⟨c⟩).toFunctor) =
        ⟨(R.objOf (e.hom.app c (v ≫ ιT))).fst, (R.objOf (e.hom.app c (v ≫ ιT))).snd,
          (R.objOf (e.hom.app c (v ≫ ιT))).iso⟩ by
      congr 1)
    exact hEq
  refine NatIso.ofComponents (fun v => ?_) (fun {v₁ v₂} f => ?_)
  · have hnat : R.space.map w (e.hom.app b (v.down.as ≫ ιT)) =
        e.hom.app b' (w.unop ≫ v.down.as ≫ ιT) := by
      have h1 := e.hom.naturality w
      have h2 := CategoryTheory.congr_fun h1 ((v.down.as ≫ ιT) : (yoneda.obj F).obj b)
      simpa using h2.symm
    let niso := (R.naturality w).app (ULift.up (Discrete.mk (e.hom.app b (v.down.as ≫ ιT))))
    have heq_obj : R.objOf (e.hom.app b' ((w.unop ≫ v.down.as) ≫ ιT)) =
        R.objOf (R.space.map w (e.hom.app b (v.down.as ≫ ιT))) := by
      rw [Category.assoc, hnat]
    let x₁ : CategoricalPullback (p.app ⟨b'⟩).toFunctor (t.app ⟨b'⟩).toFunctor :=
      ⟨(objAt b' (w.unop ≫ v.down.as)).fst.obj, (objAt b' (w.unop ≫ v.down.as)).snd,
        (objAt b' (w.unop ≫ v.down.as)).iso⟩
    let x₂ : CategoricalPullback (p.app ⟨b'⟩).toFunctor (t.app ⟨b'⟩).toFunctor :=
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t w).obj
        ⟨(objAt b v.down.as).fst.obj, (objAt b v.down.as).snd, (objAt b v.down.as).iso⟩
    let iso : x₁ ≅ x₂ :=
      eqToIso (hobj_eq b' (w.unop ≫ v.down.as)) ≪≫
        eqToIso heq_obj ≪≫
        niso ≪≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t w).mapIso (eqToIso (hobj_eq b v.down.as).symm)
    have hhi_fst : iso.hom.fst ≫ iso.inv.fst = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.fst iso.hom_inv_id
    have hhi_snd : iso.hom.snd ≫ iso.inv.snd = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.snd iso.hom_inv_id
    have hih_fst : iso.inv.fst ≫ iso.hom.fst = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.fst iso.inv_hom_id
    have hih_snd : iso.inv.snd ≫ iso.hom.snd = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.snd iso.inv_hom_id
    have h2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (Pseudofunctor.StrongTrans.vcomp W.objects.ι p) t w).obj (objAt b v.down.as)).iso.hom =
        x₂.iso.hom := by
      dsimp only [TauCeti.Stack.twoFiberProduct.map, TauCeti.Stack.twoFiberProduct.mapIso, x₂,
        Iso.trans_hom]
      have h := hι_nat (objAt b v.down.as).fst
      exact congrArg (fun a => a ≫ _ ≫ _) h
    have hw_hom : ((Pseudofunctor.StrongTrans.vcomp W.objects.ι p).app ⟨b'⟩).toFunctor.map
          (ObjectProperty.homMk iso.hom.fst) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (Pseudofunctor.StrongTrans.vcomp W.objects.ι p) t w).obj (objAt b v.down.as)).iso.hom =
        (objAt b' (w.unop ≫ v.down.as)).iso.hom ≫ (t.app ⟨b'⟩).toFunctor.map iso.hom.snd := by
      rw [h2]
      exact iso.hom.w
    have hw_inv : ((Pseudofunctor.StrongTrans.vcomp W.objects.ι p).app ⟨b'⟩).toFunctor.map
          (ObjectProperty.homMk iso.inv.fst) ≫
        (objAt b' (w.unop ≫ v.down.as)).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (Pseudofunctor.StrongTrans.vcomp W.objects.ι p) t w).obj (objAt b v.down.as)).iso.hom ≫
          (t.app ⟨b'⟩).toFunctor.map iso.inv.snd := by
      rw [h2]
      exact iso.inv.w
    exact { hom := ⟨ObjectProperty.homMk iso.hom.fst, iso.hom.snd, hw_hom⟩
            inv := ⟨ObjectProperty.homMk iso.inv.fst, iso.inv.snd, hw_inv⟩
            hom_inv_id := CategoricalPullback.Hom.ext (ObjectProperty.hom_ext _ hhi_fst) hhi_snd
            inv_hom_id := CategoricalPullback.Hom.ext (ObjectProperty.hom_ext _ hih_fst) hih_snd }
  · have hv : v₁ = v₂ := by
      cases v₁; cases v₂; congr 1; exact Discrete.ext (Discrete.eq_of_hom f)
    subst hv
    have hf : f = 𝟙 v₁ := Subsingleton.elim _ _
    subst hf
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]

private theorem closedSubstackSpaceRep_exists
    {S Y : StackInGroupoids.{u}} (W : ClosedSubstack S)
    [W.objects.IsClosedUnderMapObj]
    (p : StackInGroupoids.Hom S Y)
    {B₀ : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack B₀) Y)
    (R : SpaceRep p t) (F : Scheme.{u}) (e : yoneda.obj F ≅ R.space)
    (T : Scheme.{u}) (ιT : T ⟶ F) [AlgebraicGeometry.IsClosedImmersion ιT]
    (hmem : ∀ (Z : Scheme.{u}) (u : Z ⟶ F),
      (∃ v : Z ⟶ T, v ≫ ιT = u) ↔
        W.objects.prop ⟨op Z⟩
          ((S.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
            (R.objOf (e.hom.app (op F) (𝟙 F))).fst)) :
    ∃ (Q : SpaceRep (Pseudofunctor.StrongTrans.vcomp W.objects.ι p) t)
      (eT : yoneda.obj T ≅ Q.space),
      eT.hom ≫ Q.toBase = yoneda.map ιT ≫ e.hom ≫ R.toBase := by
  let objAt : ∀ (b : Scheme.{u}ᵒᵖ) (v : b.unop ⟶ T),
      CategoricalPullback ((Pseudofunctor.StrongTrans.vcomp W.objects.ι p).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor := fun b v =>
    let c := R.objOf (e.hom.app b (v ≫ ιT))
    have hW1 := (hmem b.unop (v ≫ ιT)).mp ⟨v, rfl⟩
    let iso := (R.objOf_fst_pullback_iso e (v ≫ ιT)).some
    have hW : W.objects.prop ⟨b⟩ c.fst := hW_prop_of_iso W iso.symm hW1
    ⟨⟨c.fst, hW⟩, c.snd, c.iso⟩
  let E : ∀ b : Scheme.{u}ᵒᵖ, (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ ⥤
      CategoricalPullback ((Pseudofunctor.StrongTrans.vcomp W.objects.ι p).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun v => objAt b v.down.as
      map := fun {v₁ v₂} k => eqToHom (congrArg (objAt b) (Discrete.eq_of_hom k))
      map_id := fun _ => rfl
      map_comp := fun _ _ => (eqToHom_trans _ _).symm }
  let Q : SpaceRep (Pseudofunctor.StrongTrans.vcomp W.objects.ι p) t :=
    { space := yoneda.obj T
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj T
      equiv := E
      isEquivalence := fun b =>
        closedSubstackSpaceRep_isEquiv W p t R F e T ιT hmem objAt
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => HEq.rfl) b
      naturality := fun {_ _} w =>
        closedSubstackSpaceRep_natIso W p t R F e T ιT objAt
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => HEq.rfl) w }
  refine ⟨Q, Iso.refl (yoneda.obj T), ?_⟩
  ext b v
  have h1 : Q.toBase.app b v = (R.objOf (e.hom.app b (v ≫ ιT))).snd.down.as := rfl
  have h2 : (e.hom ≫ R.toBase).app b (v ≫ ιT) =
      (R.objOf (e.hom.app b (v ≫ ιT))).snd.down.as := by
    have := R.toBase_pointOf (R.objOf (e.hom.app b (v ≫ ιT)))
    rw [R.pointOf_objOf] at this
    exact this
  change Q.toBase.app b v = (e.hom ≫ R.toBase).app b (v ≫ ιT)
  rw [h1, h2]

/-- Pulling back a closed substack `W` of `S` along a scheme `F` representing a
2-fibre product `R : SpaceRep p t` produces a closed immersion `ιT : T ⟶ F`
together with a `SpaceRep` of `(W.objects.ι.vcomp p) ×_Y h_{B₀}` by `yoneda.obj T`
whose projection to `h_{B₀}` is `yoneda.map ιT ≫ e.hom ≫ R.toBase`, and whose
`Z`-points are precisely the morphisms `u : Z ⟶ F` pulling the universal object
`sF` back into `W`. -/
@[blueprint "finite_eq_residue_pullback"]
theorem finiteEqResidue_closedSubstack_pullback
    {S Y : StackInGroupoids.{u}}
    (W : ClosedSubstack S)
    (p : StackInGroupoids.Hom S Y)
    {B₀ : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack B₀) Y)
    (R : SpaceRep p t)
    (F : Scheme.{u}) (e : yoneda.obj F ≅ R.space) :
    letI : W.objects.IsClosedUnderMapObj := W.isClosedUnderMapObj
    let sF : S.toSchPseudofunctor.obj ⟨op F⟩ := (R.objOf (e.hom.app (op F) (𝟙 F))).fst
    ∃ (T : Scheme.{u}) (ιT : T ⟶ F) (_ : AlgebraicGeometry.IsClosedImmersion ιT)
      (Q : SpaceRep (Pseudofunctor.StrongTrans.vcomp W.objects.ι p) t)
      (eT : yoneda.obj T ≅ Q.space),
      eT.hom ≫ Q.toBase = yoneda.map ιT ≫ e.hom ≫ R.toBase ∧
      (∀ (Z : Scheme.{u}) (u : Z ⟶ F),
        (∃ v : Z ⟶ T, v ≫ ιT = u) ↔
          W.objects.prop ⟨op Z⟩ ((S.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj sF)) := by
  classical
  let : W.objects.IsClosedUnderMapObj := W.isClosedUnderMapObj
  let sF : S.toSchPseudofunctor.obj ⟨op F⟩ := (R.objOf (e.hom.app (op F) (𝟙 F))).fst
  let tF : (schemeStack F).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv F S).inverse.obj sF
  obtain ⟨RW, hRW⟩ := W.isClosedImmersion.2.2 F tF
  obtain ⟨hrep, hprop⟩ := hRW
  obtain ⟨T, ιT, fst, hpull⟩ := hrep (𝟙 (yoneda.obj F))
  have hci : AlgebraicGeometry.IsClosedImmersion ιT := hprop (𝟙 (yoneda.obj F)) fst ιT hpull
  have : AlgebraicGeometry.IsClosedImmersion ιT := hci
  have hfst : IsIso fst := hpull.isIso_fst_of_isIso
  have hfst_base : fst ≫ RW.toBase = yoneda.map ιT := hpull.w.trans (Category.comp_id _)
  have htF_obj : ∀ {Z : Scheme.{u}} (u : Z ⟶ F),
      (tF.app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk u)) =
        (S.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj sF := fun _ => rfl
  have hmem : ∀ (Z : Scheme.{u}) (u : Z ⟶ F),
      (∃ v : Z ⟶ T, v ≫ ιT = u) ↔
        W.objects.prop ⟨op Z⟩ ((S.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj sF) := by
    intro Z u
    constructor
    · rintro ⟨v, rfl⟩
      let w : RW.space.obj (op Z) := fst.app (op Z) v
      have hw_base : RW.toBase.app (op Z) w = v ≫ ιT := by
        have := congrArg (fun α : yoneda.obj T ⟶ yoneda.obj F => α.app (op Z) v) hfst_base
        simpa [w] using this
      let c := RW.objOf w
      have hc_snd : c.snd = ULift.up (Discrete.mk (v ≫ ιT)) := by
        have htb := RW.toBase_pointOf c
        rw [RW.pointOf_objOf] at htb
        cases hc : c.snd with
        | up d =>
          cases d with
          | mk g =>
            congr 2
            have : RW.toBase.app (op Z) w = g := by
              rw [hc] at htb
              exact htb
            exact this.symm.trans hw_base
      have hiso : c.fst.obj ≅ (tF.app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk (v ≫ ιT))) :=
        c.iso ≪≫ eqToIso (congrArg (tF.app ⟨op Z⟩).toFunctor.obj hc_snd)
      rw [← htF_obj (v ≫ ιT)]
      exact hW_prop_of_iso W hiso c.fst.property
    · intro hW
      let c : CategoricalPullback (W.objects.ι.app ⟨op Z⟩).toFunctor (tF.app ⟨op Z⟩).toFunctor :=
        ⟨⟨(S.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj sF, hW⟩,
          ULift.up (Discrete.mk u),
          Iso.refl _⟩
      let w : RW.space.obj (op Z) := RW.pointOf c
      let v : Z ⟶ T := (asIso fst).inv.app (op Z) w
      refine ⟨v, ?_⟩
      have h1 : fst.app (op Z) v = w := by simp [v]
      have h2 : RW.toBase.app (op Z) w = u := RW.toBase_pointOf c
      have h3 := congrArg (fun α : yoneda.obj T ⟶ yoneda.obj F => α.app (op Z) v) hfst_base
      simpa [h1, h2] using h3.symm
  obtain ⟨Q, eT, hbase⟩ := closedSubstackSpaceRep_exists W p t R F e T ιT hmem
  exact ⟨T, ιT, hci, Q, eT, hbase, hmem⟩

end HodgeAtoms.Stack
