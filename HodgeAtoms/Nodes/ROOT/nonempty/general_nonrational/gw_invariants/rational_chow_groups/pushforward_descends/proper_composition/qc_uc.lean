module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.twoFibreProductCompMap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

section Helpers

open Opposite Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The continuous map on stack points chosen by `points_map_continuous` sends the class of a
field point `(S, x)` to the class of `(S, φ(x))`. -/
theorem pointsMap_mk {A C : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom A C)
    (S : Scheme.{u}) (hS : IsSpecOfField S) (x : A.toSchPseudofunctor.obj (.mk (op S))) :
    Classical.choose (points_map_continuous φ)
      (Quot.mk _ ⟨S, hS, x⟩ : StackPoints A) =
      (Quot.mk _ ⟨S, hS, (φ.app (.mk (op S))).toFunctor.obj x⟩ : StackPoints C) := by
  classical
  have hf := (Classical.choose_spec (points_map_continuous φ)).2
  let tx : StackInGroupoids.Hom (schemeStack S) A :=
    { app := fun b =>
        Cat.Hom.ofFunctor
          { obj := fun u => (A.toSchPseudofunctor.map u.down.as.op.toLoc).toFunctor.obj x
            map := fun {u v} h =>
              eqToHom (by
                have heq : u.down.as = v.down.as := hom_eq (yoneda.obj S) h
                rw [heq])
            map_id := fun _ => by simp
            map_comp := fun _ _ => by simp }
      naturality := fun {a b} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun v => (Cat.Hom.toNatIso (A.toSchPseudofunctor.mapComp v.down.as.op.toLoc u)).app x)
          (fun {v w} h => by
            cases v with | up v =>
            cases w with | up w =>
            cases v with | mk v =>
            cases w with | mk w =>
            obtain rfl : v = w := hom_eq (yoneda.obj S) h
            change eqToHom rfl ≫ _ = _ ≫ (A.toSchPseudofunctor.map u).toFunctor.map (eqToHom rfl)
            simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _).symm))
      naturality_naturality := fun {a b u v} η => by
        obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext w
        simp
      naturality_id := fun a => by
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext w
        have hru := congrArg (fun t => t.toNatTrans.app x)
          (A.toSchPseudofunctor.map₂_right_unitor w.down.as.op.toLoc)
        rw [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom] at hru
        dsimp [Cat.Hom.isoMk] at hru ⊢
        simp only [Category.comp_id] at hru ⊢
        exact hru.symm
      naturality_comp := fun {a b c} u v => by
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext w
        have hass := congrArg (fun t => t.toNatTrans.app x)
          (A.toSchPseudofunctor.map₂_associator w.down.as.op.toLoc u v)
        rw [Bicategory.Strict.associator_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom] at hass
        dsimp [Cat.Hom.isoMk] at hass ⊢
        have hinv1 : (A.toSchPseudofunctor.mapComp w.down.as.op.toLoc (u ≫ v)).inv.toNatTrans.app x ≫
            (A.toSchPseudofunctor.mapComp w.down.as.op.toLoc (u ≫ v)).hom.toNatTrans.app x = 𝟙 _ :=
          Cat.Hom.inv_hom_id_toNatTrans_app _ _
        have hinv2 : (A.toSchPseudofunctor.mapComp u v).inv.toNatTrans.app
              ((A.toSchPseudofunctor.map w.down.as.op.toLoc).toFunctor.obj x) ≫
            (A.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app
              ((A.toSchPseudofunctor.map w.down.as.op.toLoc).toFunctor.obj x) = 𝟙 _ :=
          Cat.Hom.inv_hom_id_toNatTrans_app _ _
        have h1 := congrArg (· ≫
          (A.toSchPseudofunctor.mapComp w.down.as.op.toLoc (u ≫ v)).hom.toNatTrans.app x ≫
          (A.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app
            ((A.toSchPseudofunctor.map w.down.as.op.toLoc).toFunctor.obj x)) hass
        dsimp at h1
        simp only [Category.assoc] at h1
        rw [← Category.assoc ((A.toSchPseudofunctor.mapComp w.down.as.op.toLoc (u ≫ v)).inv.toNatTrans.app x),
          hinv1] at h1
        erw [Category.id_comp, Category.id_comp, Category.id_comp, hinv2, Category.comp_id] at h1
        simp only [Category.id_comp, Category.comp_id]
        exact h1 }
  have ⟨K, hK, ⟨eS⟩⟩ := hS
  obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
  let s : S := eS.inv.base ⟨I, hI.isPrime⟩
  have hptA : dmFiniteTypeProperStacks.pointOfScheme A S tx s =
      (Quot.mk _ ⟨S, hS, x⟩ : StackPoints A) := by
    refine Quot.sound ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, S.fromSpecResidueField s, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (A.toSchPseudofunctor.mapId _)).app _ ≪≫
      (A.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (A.toSchPseudofunctor.mapId (.mk (op S)))).app x)
  have hptC : dmFiniteTypeProperStacks.pointOfScheme C S (tx.vcomp φ) s =
      (Quot.mk _ ⟨S, hS, (φ.app (.mk (op S))).toFunctor.obj x⟩ : StackPoints C) := by
    refine Quot.sound ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, S.fromSpecResidueField s, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (C.toSchPseudofunctor.mapId _)).app _ ≪≫
      (C.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
        ((φ.app (.mk (op S))).toFunctor.mapIso
          ((Cat.Hom.toNatIso (A.toSchPseudofunctor.mapId (.mk (op S)))).app x))
  rw [← hptA, ← hptC]
  exact hf S tx s

/-- Equality of two field points in `StackPoints A` is witnessed by a single common field extension
over which the pulled-back objects are isomorphic. -/
theorem stackPoints_exact {A : StackInGroupoids.{u}}
    {a b : StackFieldPoint A.toSchPseudofunctor} :
    (Quot.mk _ a : StackPoints A) = Quot.mk _ b ↔
    ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
      Nonempty ((A.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
        (A.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
  constructor
  · intro hab
    have hspec_pt : ∀ {S : Scheme.{u}}, IsSpecOfField S → Nonempty S := by
      rintro S ⟨K, hK, ⟨eS⟩⟩
      obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
      exact ⟨eS.inv.base ⟨I, hI.isPrime⟩⟩
    have hspec_sub : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S := by
      rintro S ⟨K, hK, ⟨eS⟩⟩
      let : Field K := hK.toField
      refine ⟨fun x y => ?_⟩
      have hinj : Function.Injective eS.hom.base :=
        Function.LeftInverse.injective (g := eS.inv.base) fun z => by
          change (eS.hom ≫ eS.inv).base z = z
          rw [eS.hom_inv_id]; rfl
      apply hinj
      have hbot : ∀ P : PrimeSpectrum K, P.asIdeal = ⊥ := fun P => by
        rw [eq_bot_iff]
        intro r hr
        by_contra hr0
        exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hr (isUnit_iff_ne_zero.mpr hr0))
      exact PrimeSpectrum.ext ((hbot (eS.hom.base x)).trans (hbot (eS.hom.base y)).symm)
    have heqv := Quot.eq.mp hab
    clear hab
    induction heqv with
    | rel x y h => exact h
    | refl x => exact ⟨x.S, x.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
    | symm x y _ ih =>
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
      exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans x y z _ _ ih₁ ih₂ =>
      obtain ⟨L₁, hL₁, i₁, j₁, ⟨e₁⟩⟩ := ih₁
      obtain ⟨L₂, hL₂, i₂, j₂, ⟨e₂⟩⟩ := ih₂
      obtain ⟨x₁⟩ := hspec_pt hL₁
      obtain ⟨x₂⟩ := hspec_pt hL₂
      have : Subsingleton y.S := hspec_sub y.isSpecOfField
      obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j₁) (g := i₂)
        x₁ x₂ (Subsingleton.elim _ _)
      let P := pullback j₁ i₂
      let L := Spec (P.residueField w)
      have hL : IsSpecOfField L := ⟨P.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let π₁ : L ⟶ L₁ := P.fromSpecResidueField w ≫ pullback.fst j₁ i₂
      let π₂ : L ⟶ L₂ := P.fromSpecResidueField w ≫ pullback.snd j₁ i₂
      have hcomm : π₁ ≫ j₁ = π₂ ≫ i₂ := by
        dsimp [π₁, π₂]
        rw [Category.assoc, Category.assoc, pullback.condition]
      refine ⟨L, hL, π₁ ≫ i₁, π₂ ≫ j₂, ⟨?_⟩⟩
      have hmid : (j₁.op.toLoc ≫ π₁.op.toLoc) = (i₂.op.toLoc ≫ π₂.op.toLoc) := by
        change (π₁ ≫ j₁).op.toLoc = (π₂ ≫ i₂).op.toLoc
        rw [hcomm]
      exact (Cat.Hom.toNatIso (A.toSchPseudofunctor.mapComp i₁.op.toLoc π₁.op.toLoc)).app x.x ≪≫
        (A.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.mapIso e₁ ≪≫
        (Cat.Hom.toNatIso (A.toSchPseudofunctor.mapComp j₁.op.toLoc π₁.op.toLoc)).symm.app y.x ≪≫
        eqToIso (by rw [hmid]) ≪≫
        (Cat.Hom.toNatIso (A.toSchPseudofunctor.mapComp i₂.op.toLoc π₂.op.toLoc)).app y.x ≪≫
        (A.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.mapIso e₂ ≪≫
        (Cat.Hom.toNatIso (A.toSchPseudofunctor.mapComp j₂.op.toLoc π₂.op.toLoc)).symm.app z.x
  · rintro ⟨L, hL, i, j, e⟩
    exact Quot.sound ⟨L, hL, i, j, e⟩

set_option backward.isDefEq.respectTransparency false in
/-- Given `u : h_U ⟶ Y ×_Z h_T`, the canonical base-change morphism `X ×_Y h_U ⟶ X ×_Z h_T`. -/
noncomputable def twoFibreProductPullbackMap {X Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Z)
    {U : Scheme.{u}} (u : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} q t)) :
    StackInGroupoids.Hom
      (twoFibreProductStack p (u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)))
      (twoFibreProductStack (p.vcomp q) t) where
  app b :=
    Cat.Hom.ofFunctor
      { obj := fun x =>
          ⟨x.fst, ((u.app b).toFunctor.obj x.snd).snd,
            (q.app b).toFunctor.mapIso x.iso ≪≫ ((u.app b).toFunctor.obj x.snd).iso⟩
        map := fun {x₁ x₂} k =>
          ⟨k.fst, ((u.app b).toFunctor.map k.snd).snd, by
            change (q.app b).toFunctor.map ((p.app b).toFunctor.map k.fst) ≫
                ((q.app b).toFunctor.map x₂.iso.hom ≫ ((u.app b).toFunctor.obj x₂.snd).iso.hom) =
              ((q.app b).toFunctor.map x₁.iso.hom ≫ ((u.app b).toFunctor.obj x₁.snd).iso.hom) ≫
                (t.app b).toFunctor.map ((u.app b).toFunctor.map k.snd).snd
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, k.w,
              CategoryTheory.Functor.map_comp, Category.assoc]
            erw [((u.app b).toFunctor.map k.snd).w, ← Category.assoc]⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext
          · rfl
          · exact congrArg (fun m => m.snd) ((u.app b).toFunctor.map_id x.snd)
        map_comp := fun k₁ k₂ => by
          apply CategoricalPullback.hom_ext
          · rfl
          · exact congrArg (fun m => m.snd) ((u.app b).toFunctor.map_comp k₁.snd k₂.snd) }
  naturality {a b} w :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso
        (Iso.refl _)
        ((CategoricalPullback.π₂ (q.app b).toFunctor (t.app b).toFunctor).mapIso
          ((Cat.Hom.toNatIso (u.naturality w)).app x.snd))
        (by
          let y := u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)
          have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app p q w x.fst
          have hw := ((u.naturality w).hom.toNatTrans.app x.snd).w
          have hy_hom : ((u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)).naturality w).hom.toNatTrans.app x.snd =
              ((u.naturality w).hom.toNatTrans.app x.snd).fst :=
            (Pseudofunctor.StrongTrans.comp_naturality_hom_app u
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t) w x.snd).trans (Category.comp_id _)
          have hnat := (Cat.Hom.toNatIso (q.naturality w)).hom.naturality x.iso.hom
          dsimp only [Iso.refl_hom, CategoryTheory.Functor.comp_obj, twoFibreProductStack,
            StackInGroupoids.twoFiberProduct]
          erw [CategoryTheory.Functor.map_id, Category.id_comp, twoFibreProduct_map_obj_iso_hom.{u, u + 1}, hc]
          simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc]
          erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}, ← hw, twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
          dsimp at hnat ⊢
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
          erw [← hy_hom, ← CategoryTheory.Functor.map_comp_assoc (q.app b).toFunctor
              (((u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)).naturality w).inv.toNatTrans.app x.snd),
            Cat.Hom.inv_hom_id_toNatTrans_app, CategoryTheory.Functor.map_id, Category.id_comp]
          erw [← Category.assoc ((q.app b).toFunctor.map ((Y.toSchPseudofunctor.map w).toFunctor.map x.iso.hom)),
            hnat, Category.assoc]
          rfl))
      (fun {x₁ x₂} k => by
        apply CategoricalPullback.hom_ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact congrArg (fun m => m.snd)
            ((Cat.Hom.toNatIso (u.naturality w)).hom.naturality k.snd)))
  naturality_naturality {a b w₁ w₂} η := by
    obtain rfl : w₁ = w₂ := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext <;> simp
  naturality_id a := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext
    · change 𝟙 _ ≫ ((twoFibreProductMapId.{u, u + 1} (p.vcomp q) t a.as).hom.app
          ⟨x.fst, ((u.app a).toFunctor.obj x.snd).snd,
            (q.app a).toFunctor.mapIso x.iso ≪≫ ((u.app a).toFunctor.obj x.snd).iso⟩).fst =
        ((twoFibreProductMapId.{u, u + 1} p (u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t))
          a.as).hom.app x).fst ≫ 𝟙 _ ≫ 𝟙 _
      rw [(twoFibreProductMapId_app.{u, u + 1} (p.vcomp q) t a.as _).1,
        (twoFibreProductMapId_app.{u, u + 1} p (u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t))
          a.as x).1]
      exact (Category.id_comp _).trans
        ((congrArg (fun k => _ ≫ k) (Category.comp_id _)).trans (Category.comp_id _)).symm
    · exact (show ∀ {s₁ s₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op (unop a.as)))}
          (f g : s₁ ⟶ s₂), f = g from fun _ _ => Subsingleton.elim _ _) _ _
  naturality_comp {a b c} w₁ w₂ := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
    apply CategoricalPullback.hom_ext
    · change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} (p.vcomp q) t w₁.as w₂.as (w₁.as ≫ w₂.as) rfl).hom.app
          ⟨x.fst, ((u.app a).toFunctor.obj x.snd).snd,
            (q.app a).toFunctor.mapIso x.iso ≪≫ ((u.app a).toFunctor.obj x.snd).iso⟩).fst =
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} p (u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t))
          w₁.as w₂.as (w₁.as ≫ w₂.as) rfl).hom.app x).fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
            (X.toSchPseudofunctor.map w₂).toFunctor.map (𝟙 _) ≫ 𝟙 _
      rw [(twoFibreProductMapComp_app.{u, u + 1} (p.vcomp q) t w₁.as w₂.as _).1,
        (twoFibreProductMapComp_app.{u, u + 1} p (u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t))
          w₁.as w₂.as x).1]
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      erw [Category.comp_id]
    · exact (show ∀ {s₁ s₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op (unop c.as)))}
          (f g : s₁ ⟶ s₂), f = g from fun _ _ => Subsingleton.elim _ _) _ _

set_option backward.isDefEq.respectTransparency false in
/-- Surjectivity onto the fibre product on stack points: points of `X ×_Z h_T` and `h_U` with the
same image in `|Y ×_Z h_T|` lift to a point of `|X ×_Y h_U|`. -/
theorem twoFibreProduct_fib_surj {X Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Z)
    {U : Scheme.{u}} (u : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack q t))
    (a : dmFiniteTypeProperStacks.points (twoFibreProductStack (p.vcomp q) t))
    (b : dmFiniteTypeProperStacks.points (schemeStack U))
    (hab : Classical.choose (points_map_continuous (twoFibreProductCompMap p q t)) a =
      Classical.choose (points_map_continuous u) b) :
    ∃ c : dmFiniteTypeProperStacks.points
        (twoFibreProductStack p (u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t))),
      Classical.choose (points_map_continuous (twoFibreProductPullbackMap p q t u)) c = a ∧
      Classical.choose (points_map_continuous
        (X := twoFibreProductStack p (u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)))
        (Y := schemeStack U)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
          (u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)))) c = b := by
  induction a using Quot.ind with
  | _ a =>
  induction b using Quot.ind with
  | _ b =>
  rcases a with ⟨Sa, hSa, xa⟩
  rcases b with ⟨Sb, hSb, xb⟩
  rw [pointsMap_mk, pointsMap_mk] at hab
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := stackPoints_exact.mp hab
  dsimp only [twoFibreProductStack, StackInGroupoids.twoFiberProduct,
    TauCeti.Stack.twoFiberProduct, TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan,
    twoFibreProductCompMap] at i j e
  let xL : X.toSchPseudofunctor.obj (.mk (op L)) :=
    (X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj xa.fst
  let bL : (schemeStack U).toSchPseudofunctor.obj (.mk (op L)) :=
    ((schemeStack U).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj xb
  let e_fst : (Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
        ((p.app (.mk (op Sa))).toFunctor.obj xa.fst) ≅
      (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
        ((u.app (.mk (op Sb))).toFunctor.obj xb).fst :=
    { hom := e.hom.fst
      inv := e.inv.fst
      hom_inv_id := congrArg CategoricalPullback.Hom.fst e.hom_inv_id
      inv_hom_id := congrArg CategoricalPullback.Hom.fst e.inv_hom_id }
  let u_nat_fst : ((u.app (.mk (op L))).toFunctor.obj bL).fst ≅
      (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
        ((u.app (.mk (op Sb))).toFunctor.obj xb).fst :=
    { hom := ((u.naturality j.op.toLoc).hom.toNatTrans.app xb).fst
      inv := ((u.naturality j.op.toLoc).inv.toNatTrans.app xb).fst
      hom_inv_id := congrArg CategoricalPullback.Hom.fst
        (Cat.Hom.hom_inv_id_toNatTrans_app (u.naturality j.op.toLoc) xb)
      inv_hom_id := congrArg CategoricalPullback.Hom.fst
        (Cat.Hom.inv_hom_id_toNatTrans_app (u.naturality j.op.toLoc) xb) }
  let e_p : (p.app (.mk (op L))).toFunctor.obj xL ≅
      ((u.app (.mk (op L))).toFunctor.obj bL).fst :=
    (Cat.Hom.toNatIso (p.naturality i.op.toLoc)).app xa.fst ≪≫ e_fst ≪≫ u_nat_fst.symm
  let cObj : (twoFibreProductStack p
      (u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t))).toSchPseudofunctor.obj (.mk (op L)) :=
    ⟨xL, bL, e_p⟩
  refine ⟨(Quot.mk _ ⟨L, hL, cObj⟩ : StackPoints _), ?_, ?_⟩
  · refine (pointsMap_mk (twoFibreProductPullbackMap p q t u) L hL cObj).trans ?_
    refine Quot.sound ⟨L, hL, 𝟙 L, i, ⟨?_⟩⟩
    refine (Cat.Hom.toNatIso
      ((twoFibreProductStack (p.vcomp q) t).toSchPseudofunctor.mapId (.mk (op L)))).app _ ≪≫ ?_
    dsimp only [twoFibreProductStack, StackInGroupoids.twoFiberProduct,
      TauCeti.Stack.twoFiberProduct, twoFibreProductPullbackMap]
    let u_nat_snd : ((u.app (.mk (op L))).toFunctor.obj bL).snd ≅
        ((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
          ((u.app (.mk (op Sb))).toFunctor.obj xb).snd :=
      { hom := ((u.naturality j.op.toLoc).hom.toNatTrans.app xb).snd
        inv := ((u.naturality j.op.toLoc).inv.toNatTrans.app xb).snd
        hom_inv_id := congrArg CategoricalPullback.Hom.snd
          (Cat.Hom.hom_inv_id_toNatTrans_app (u.naturality j.op.toLoc) xb)
        inv_hom_id := congrArg CategoricalPullback.Hom.snd
          (Cat.Hom.inv_hom_id_toNatTrans_app (u.naturality j.op.toLoc) xb) }
    let e_snd : ((schemeStack T).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj xa.snd ≅
        ((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
          ((u.app (.mk (op Sb))).toFunctor.obj xb).snd :=
      { hom := e.hom.snd
        inv := e.inv.snd
        hom_inv_id := congrArg CategoricalPullback.Hom.snd e.hom_inv_id
        inv_hom_id := congrArg CategoricalPullback.Hom.snd e.inv_hom_id }
    refine CategoricalPullback.mkIso (Iso.refl xL) (u_nat_snd ≪≫ e_snd.symm) ?_
    dsimp only [Iso.refl_hom, Iso.trans_hom]
    have huw := ((u.naturality j.op.toLoc).hom.toNatTrans.app xb).w
    have hew := e.inv.w
    have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app p q i.op.toLoc xa.fst
    erw [CategoryTheory.Functor.map_id ((p.vcomp q).app (.mk (op L))).toFunctor, Category.id_comp,
      twoFibreProduct_map_obj_iso_hom.{u, u + 1}, hc]
    change _ = ((q.app (.mk (op L))).toFunctor.map e_p.hom ≫
        ((u.app (.mk (op L))).toFunctor.obj bL).iso.hom) ≫
      (t.app (.mk (op L))).toFunctor.map (u_nat_snd.hom ≫ e_snd.symm.hom)
    dsimp only [e_p, e_fst, u_nat_fst, u_nat_snd, e_snd, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    erw [← Category.assoc (((u.app (.mk (op L))).toFunctor.obj bL).iso.hom), ← huw]
    simp only [Category.assoc]
    erw [← Category.assoc ((q.app (.mk (op L))).toFunctor.map
        ((u.naturality j.op.toLoc).inv.toNatTrans.app xb).fst),
      ← CategoryTheory.Functor.map_comp,
      show ((u.naturality j.op.toLoc).inv.toNatTrans.app xb).fst ≫
          ((u.naturality j.op.toLoc).hom.toNatTrans.app xb).fst = 𝟙 _ from
        congrArg CategoricalPullback.Hom.fst (Cat.Hom.inv_hom_id_toNatTrans_app (u.naturality j.op.toLoc) xb),
      CategoryTheory.Functor.map_id, Category.id_comp]
    erw [← hew, ← Category.assoc ((q.app (.mk (op L))).toFunctor.map e.hom.fst),
      ← CategoryTheory.Functor.map_comp,
      show e.hom.fst ≫ e.inv.fst = 𝟙 _ from congrArg CategoricalPullback.Hom.fst e.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
    rfl
  · refine (pointsMap_mk
      (A := twoFibreProductStack p (u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)))
      (C := schemeStack U)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p (u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)))
      L hL cObj).trans ?_
    refine Quot.sound ⟨L, hL, 𝟙 L, j, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso ((schemeStack U).toSchPseudofunctor.mapId (.mk (op L)))).app _

/-- Intrinsic relative quasi-compactness is preserved under composition of morphisms of algebraic
stacks. -/
theorem dmStackProperComposition_qc {X Y Z : StackInGroupoids.{u}}
    (hY : IsAlgebraicStack Y) (hZ : IsAlgebraicStack Z)
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z)
    (hp_qc : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y)
        (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _)
          (Classical.choose (points_map_continuous (X := twoFibreProductStack p t)
            (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)) ⁻¹' V))
    (hq_qc : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z)
        (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _)
          (Classical.choose (points_map_continuous (X := twoFibreProductStack q t)
            (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t)) ⁻¹' V))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z)
    (V : Set (dmFiniteTypeProperStacks.points (schemeStack T)))
    (hVopen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V)
    (hVcomp : @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V) :
    @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _)
      (Classical.choose (points_map_continuous (X := twoFibreProductStack (p.vcomp q) t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p.vcomp q) t)) ⁻¹' V) := by
  let : ∀ A : StackInGroupoids.{u}, TopologicalSpace (dmFiniteTypeProperStacks.points A) :=
    dmFiniteTypeProperStacks.pointsTopology
  let fMap := twoFibreProductCompMap p q t
  let fPts := Classical.choose (points_map_continuous fMap)
  let qPts := Classical.choose (points_map_continuous (X := twoFibreProductStack q t)
    (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t))
  have hqCont : Continuous qPts :=
    (Classical.choose_spec (points_map_continuous (X := twoFibreProductStack q t)
      (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t))).1
  let rPts := Classical.choose (points_map_continuous (X := twoFibreProductStack (p.vcomp q) t)
    (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p.vcomp q) t))
  have hrfq : ∀ x, rPts x = qPts (fPts x) := by
    intro x
    induction x using Quot.ind with
    | _ x =>
    rcases x with ⟨S, hS, x⟩
    refine (pointsMap_mk (A := twoFibreProductStack (p.vcomp q) t) (C := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p.vcomp q) t) S hS x).trans ?_
    dsimp only [fPts, qPts]
    rw [pointsMap_mk fMap S hS x]
    exact (pointsMap_mk (A := twoFibreProductStack q t) (C := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t) S hS ((fMap.app (.mk (op S))).toFunctor.obj x)).symm
  have hpre : rPts ⁻¹' V = fPts ⁻¹' (qPts ⁻¹' V) := by
    ext x; simp [hrfq]
  change IsCompact (rPts ⁻¹' V)
  rw [hpre]
  let W := qPts ⁻¹' V
  have hWopen : IsOpen W := hqCont.isOpen_preimage V hVopen
  have hWcomp : IsCompact W := hq_qc T t V hVopen hVcomp
  have hYT_alg : IsAlgebraicStack (twoFibreProductStack q t) :=
    twoFibreProduct_isAlgebraicStack q t hY hZ (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj T))
  obtain ⟨u⟩ := hYT_alg.nonempty_smoothAtlas
  let g : u.U → dmFiniteTypeProperStacks.points (twoFibreProductStack q t) :=
    dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack q t) u.U u.map
  obtain ⟨hgCont, hgOpen, hgSurj⟩ := points_atlas_and_space_agreement.2 u
  have hU'open : IsOpen (g ⁻¹' W) := hgCont.isOpen_preimage W hWopen
  let ιType := { O : u.U.affineOpens // (O.1 : Set u.U) ⊆ g ⁻¹' W }
  have hcover : W ⊆ ⋃ O : ιType, g '' (O.1.1 : Set u.U) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hgSurj y
    obtain ⟨U₀, ⟨O, hOaff, rfl⟩, hxO, hOU'⟩ :=
      (Scheme.isBasis_affineOpens u.U).exists_subset_of_mem_open hy hU'open
    exact Set.mem_iUnion.mpr ⟨⟨⟨O, hOaff⟩, hOU'⟩, x, hxO, rfl⟩
  have hopen_fam : ∀ O : ιType, IsOpen (g '' (O.1.1 : Set u.U)) :=
    fun O => hgOpen _ O.1.1.isOpen
  obtain ⟨s, hs⟩ := hWcomp.elim_finite_subcover (fun O : ιType => g '' (O.1.1 : Set u.U))
    hopen_fam hcover
  have huO_ofScheme : ∀ (O : ιType) (xO : O.1.1.toScheme),
      let jO : O.1.1.toScheme ⟶ u.U := O.1.1.ι
      let uO : StackInGroupoids.Hom (schemeStack O.1.1.toScheme) (twoFibreProductStack q t) :=
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map jO)).vcomp u.map
      Classical.choose (points_map_continuous uO)
        (dmFiniteTypeProperStacks.pointOfScheme (schemeStack O.1.1.toScheme) O.1.1.toScheme
          (Pseudofunctor.StrongTrans.id _) xO) = g xO.1 := by
    intro O xO
    dsimp only
    let jO : O.1.1.toScheme ⟶ u.U := O.1.1.ι
    let uO : StackInGroupoids.Hom (schemeStack O.1.1.toScheme) (twoFibreProductStack q t) :=
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map jO)).vcomp u.map
    rw [(Classical.choose_spec (points_map_continuous uO)).2 O.1.1.toScheme
      (Pseudofunctor.StrongTrans.id _) xO]
    let kO := O.1.1.toScheme.residueField xO
    let ku := u.U.residueField xO.1
    let φres : Spec kO ⟶ Spec ku := Spec.map (jO.residueFieldMap xO)
    have hcomm : φres ≫ u.U.fromSpecResidueField xO.1 =
        O.1.1.toScheme.fromSpecResidueField xO ≫ jO :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField jO xO
    refine Quot.sound ⟨Spec kO, ⟨kO, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, φres, ⟨?_⟩⟩
    refine (Cat.Hom.toNatIso
      ((twoFibreProductStack q t).toSchPseudofunctor.mapId (.mk (op (Spec kO))))).app _ ≪≫ ?_
    refine (Cat.Hom.toNatIso
      (u.map.naturality (O.1.1.toScheme.fromSpecResidueField xO).op.toLoc)).symm.app _ ≪≫ ?_
    have hpt : (((schemeStack u.U).toSchPseudofunctor.map
        (O.1.1.toScheme.fromSpecResidueField xO).op.toLoc).toFunctor.obj
        (show (schemeStack u.U).toSchPseudofunctor.obj (.mk (op O.1.1.toScheme)) from ⟨⟨𝟙 _ ≫ jO⟩⟩)) =
        ((schemeStack u.U).toSchPseudofunctor.map
          (φres ≫ u.U.fromSpecResidueField xO.1).op.toLoc).toFunctor.obj ⟨⟨𝟙 _⟩⟩ := by
      change ULift.up (Discrete.mk (O.1.1.toScheme.fromSpecResidueField xO ≫ (𝟙 _ ≫ jO))) =
        ULift.up (Discrete.mk ((φres ≫ u.U.fromSpecResidueField xO.1) ≫ 𝟙 _))
      rw [Category.id_comp, Category.comp_id, hcomm]
    refine eqToIso (congrArg (u.map.app (.mk (op (Spec kO)))).toFunctor.obj hpt) ≪≫ ?_
    exact (Cat.Hom.toNatIso
      (u.map.naturality (φres ≫ u.U.fromSpecResidueField xO.1).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso ((twoFibreProductStack q t).toSchPseudofunctor.mapComp
        (u.U.fromSpecResidueField xO.1).op.toLoc φres.op.toLoc)).app _
  let vPts (O : ιType) :=
    let jO : O.1.1.toScheme ⟶ u.U := O.1.1.ι
    let uO : StackInGroupoids.Hom (schemeStack O.1.1.toScheme) (twoFibreProductStack q t) :=
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map jO)).vcomp u.map
    Classical.choose (points_map_continuous (twoFibreProductPullbackMap p q t uO))
  have hEq : fPts ⁻¹' W = ⋃ O ∈ s, Set.range (vPts O) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_range]
    constructor
    · intro hz
      have hfz := hs hz
      simp only [Set.mem_iUnion] at hfz
      obtain ⟨O, hOs, x, hxO, hgx⟩ := hfz
      let jO : O.1.1.toScheme ⟶ u.U := O.1.1.ι
      let uO : StackInGroupoids.Hom (schemeStack O.1.1.toScheme) (twoFibreProductStack q t) :=
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map jO)).vcomp u.map
      let xO : O.1.1.toScheme := ⟨x, hxO⟩
      let b : dmFiniteTypeProperStacks.points (schemeStack O.1.1.toScheme) :=
        dmFiniteTypeProperStacks.pointOfScheme (schemeStack O.1.1.toScheme) O.1.1.toScheme
          (Pseudofunctor.StrongTrans.id _) xO
      have hub : Classical.choose (points_map_continuous uO) b = fPts z :=
        (huO_ofScheme O xO).trans hgx
      obtain ⟨c, hvc, -⟩ := twoFibreProduct_fib_surj p q t uO z b hub.symm
      exact ⟨O, hOs, c, hvc⟩
    · rintro ⟨O, hOs, c, rfl⟩
      let jO : O.1.1.toScheme ⟶ u.U := O.1.1.ι
      let uO : StackInGroupoids.Hom (schemeStack O.1.1.toScheme) (twoFibreProductStack q t) :=
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map jO)).vcomp u.map
      let yO := uO.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)
      let pOPts := Classical.choose (points_map_continuous
        (X := twoFibreProductStack p yO) (Y := schemeStack O.1.1.toScheme)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p yO))
      have hfv : fPts (vPts O c) = Classical.choose (points_map_continuous uO) (pOPts c) := by
        induction c using Quot.ind with
        | _ c =>
        rcases c with ⟨Sc, hSc, xc⟩
        have h1 := pointsMap_mk (twoFibreProductPullbackMap p q t uO) Sc hSc xc
        have h2 := pointsMap_mk fMap Sc hSc
          (((twoFibreProductPullbackMap p q t uO).app (.mk (op Sc))).toFunctor.obj xc)
        have h3 := pointsMap_mk (A := twoFibreProductStack p yO) (C := schemeStack O.1.1.toScheme)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p yO) Sc hSc xc
        have h4 := pointsMap_mk uO Sc hSc
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p yO).app (.mk (op Sc))).toFunctor.obj xc)
        change Classical.choose (points_map_continuous fMap) (vPts O (Quot.mk _ ⟨Sc, hSc, xc⟩)) =
          Classical.choose (points_map_continuous uO) (pOPts (Quot.mk _ ⟨Sc, hSc, xc⟩))
        have hvO : vPts O (Quot.mk _ ⟨Sc, hSc, xc⟩) = _ := h1
        have hpO : pOPts (Quot.mk _ ⟨Sc, hSc, xc⟩) = _ := h3
        rw [hvO, h2, hpO, h4]
        refine Quot.sound ⟨Sc, hSc, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        refine (Cat.Hom.toNatIso
          ((twoFibreProductStack q t).toSchPseudofunctor.mapId (.mk (op Sc)))).app _ ≪≫ ?_
        refine ?_ ≪≫ (Cat.Hom.toNatIso
          ((twoFibreProductStack q t).toSchPseudofunctor.mapId (.mk (op Sc)))).symm.app _
        dsimp only [twoFibreProductStack, StackInGroupoids.twoFiberProduct,
          TauCeti.Stack.twoFiberProduct, twoFibreProductCompMap,
          twoFibreProductPullbackMap, TauCeti.Stack.twoFiberProduct.snd, fMap]
        exact CategoricalPullback.mkIso xc.iso (Iso.refl _)
          (by erw [CategoryTheory.Functor.map_id, Category.comp_id]; rfl)
      obtain ⟨xO, hxO⟩ := (isHomeomorph_stackPointsOfScheme_id O.1.1.toScheme).surjective (pOPts c)
      rw [hfv, ← hxO]
      change Classical.choose (points_map_continuous uO)
        (dmFiniteTypeProperStacks.pointOfScheme (schemeStack O.1.1.toScheme) O.1.1.toScheme
          (Pseudofunctor.StrongTrans.id _) xO) ∈ W
      rw [huO_ofScheme O xO]
      exact O.2 xO.2
  rw [hEq]
  refine Set.Finite.isCompact_biUnion s.finite_toSet (fun O _ => ?_)
  let jO : O.1.1.toScheme ⟶ u.U := O.1.1.ι
  let uO : StackInGroupoids.Hom (schemeStack O.1.1.toScheme) (twoFibreProductStack q t) :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map jO)).vcomp u.map
  let yO := uO.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)
  have : IsAffine O.1.1.toScheme := O.1.2
  have hSO_comp : IsCompact
      (Set.univ : Set (dmFiniteTypeProperStacks.points (schemeStack O.1.1.toScheme))) := by
    have hhomeo := isHomeomorph_stackPointsOfScheme_id O.1.1.toScheme
    have : CompactSpace O.1.1.toScheme := inferInstance
    change @IsCompact (StackPoints (schemeStack O.1.1.toScheme)) _ Set.univ
    rw [← hhomeo.surjective.range_eq]
    exact isCompact_range hhomeo.continuous
  have hXO_comp : IsCompact
      (Set.univ : Set (dmFiniteTypeProperStacks.points (twoFibreProductStack p yO))) := by
    simpa using hp_qc O.1.1.toScheme yO Set.univ isOpen_univ hSO_comp
  rw [← Set.image_univ]
  exact hXO_comp.image
    (Classical.choose_spec (points_map_continuous (twoFibreProductPullbackMap p q t uO))).1

/-- Universal closedness on stack points is preserved under composition of morphisms of algebraic
stacks. -/
theorem dmStackProperComposition_uc {X Y Z : StackInGroupoids.{u}}
    (hY : IsAlgebraicStack Y) (hZ : IsAlgebraicStack Z)
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z)
    (hp_uc : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y),
        @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
          (dmFiniteTypeProperStacks.pointsTopology _)
          (Classical.choose (points_map_continuous (X := twoFibreProductStack p t)
            (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t))))
    (hq_uc : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z),
        @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
          (dmFiniteTypeProperStacks.pointsTopology _)
          (Classical.choose (points_map_continuous (X := twoFibreProductStack q t)
            (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t))))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z) :
    @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _)
      (Classical.choose (points_map_continuous (X := twoFibreProductStack (p.vcomp q) t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p.vcomp q) t))) := by
  let : ∀ A : StackInGroupoids.{u}, TopologicalSpace (dmFiniteTypeProperStacks.points A) :=
    dmFiniteTypeProperStacks.pointsTopology
  let fMap := twoFibreProductCompMap p q t
  let fPts := Classical.choose (points_map_continuous fMap)
  let qPts := Classical.choose (points_map_continuous (X := twoFibreProductStack q t)
    (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t))
  let rPts := Classical.choose (points_map_continuous (X := twoFibreProductStack (p.vcomp q) t)
    (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p.vcomp q) t))
  have hrfq : rPts = qPts ∘ fPts := by
    funext x
    induction x using Quot.ind with
    | _ x =>
    rcases x with ⟨S, hS, x⟩
    refine (pointsMap_mk (A := twoFibreProductStack (p.vcomp q) t) (C := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p.vcomp q) t) S hS x).trans ?_
    dsimp only [Function.comp, fPts, qPts]
    rw [pointsMap_mk fMap S hS x]
    exact (pointsMap_mk (A := twoFibreProductStack q t) (C := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t) S hS ((fMap.app (.mk (op S))).toFunctor.obj x)).symm
  change IsClosedMap rPts
  rw [hrfq]
  refine IsClosedMap.comp (hq_uc T t) ?_
  have hYT_alg : IsAlgebraicStack (twoFibreProductStack q t) :=
    twoFibreProduct_isAlgebraicStack q t hY hZ (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj T))
  obtain ⟨u⟩ := hYT_alg.nonempty_smoothAtlas
  let g : u.U → dmFiniteTypeProperStacks.points (twoFibreProductStack q t) :=
    dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack q t) u.U u.map
  obtain ⟨_, hgOpen, hgSurj⟩ := points_atlas_and_space_agreement.2 u
  let y := u.map.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)
  let vPts := Classical.choose (points_map_continuous (twoFibreProductPullbackMap p q t u.map))
  have hvCont : Continuous vPts :=
    (Classical.choose_spec (points_map_continuous (twoFibreProductPullbackMap p q t u.map))).1
  let pUPts := Classical.choose (points_map_continuous (X := twoFibreProductStack p y)
    (Y := schemeStack u.U) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y))
  have hpUClosed : IsClosedMap pUPts := hp_uc u.U y
  let iU : u.U → dmFiniteTypeProperStacks.points (schemeStack u.U) :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack u.U).toSchPseudofunctor)
  have hiUCont : Continuous iU := (isHomeomorph_stackPointsOfScheme_id u.U).continuous
  have hgu : ∀ s : u.U, g s = Classical.choose (points_map_continuous u.map) (iU s) := fun s =>
    ((Classical.choose_spec (points_map_continuous u.map)).2 u.U
      (Pseudofunctor.StrongTrans.id _) s).symm
  intro C hC
  have hpre_eq : g ⁻¹' (fPts '' C) = iU ⁻¹' (pUPts '' (vPts ⁻¹' C)) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨a, haC, hfa⟩
      obtain ⟨c, hvc, hpc⟩ := twoFibreProduct_fib_surj p q t u.map a (iU s) (hfa.trans (hgu s))
      exact ⟨c, by change vPts c ∈ C; rw [show vPts c = a from hvc]; exact haC, hpc⟩
    · rintro ⟨c, hcC, hpc⟩
      refine ⟨vPts c, hcC, ?_⟩
      rw [hgu s, ← hpc]
      induction c using Quot.ind with
      | _ c =>
      rcases c with ⟨Sc, hSc, xc⟩
      have h1 := pointsMap_mk (twoFibreProductPullbackMap p q t u.map) Sc hSc xc
      have h2 := pointsMap_mk fMap Sc hSc
        (((twoFibreProductPullbackMap p q t u.map).app (.mk (op Sc))).toFunctor.obj xc)
      have h3 := pointsMap_mk (A := twoFibreProductStack p y) (C := schemeStack u.U)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y) Sc hSc xc
      have h4 := pointsMap_mk u.map Sc hSc
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y).app (.mk (op Sc))).toFunctor.obj xc)
      have hv1 : vPts (Quot.mk _ ⟨Sc, hSc, xc⟩) = _ := h1
      have hf2 : fPts (Quot.mk _ ⟨Sc, hSc,
          ((twoFibreProductPullbackMap p q t u.map).app (.mk (op Sc))).toFunctor.obj xc⟩) = _ := h2
      have hp3 : pUPts (Quot.mk _ ⟨Sc, hSc, xc⟩) = _ := h3
      change fPts (vPts (Quot.mk _ ⟨Sc, hSc, xc⟩)) =
        Classical.choose (points_map_continuous u.map) (pUPts (Quot.mk _ ⟨Sc, hSc, xc⟩))
      rw [hv1, hf2, hp3, h4]
      refine Quot.sound ⟨Sc, hSc, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      refine (Cat.Hom.toNatIso
        ((twoFibreProductStack q t).toSchPseudofunctor.mapId (.mk (op Sc)))).app _ ≪≫ ?_
      refine ?_ ≪≫ (Cat.Hom.toNatIso
        ((twoFibreProductStack q t).toSchPseudofunctor.mapId (.mk (op Sc)))).symm.app _
      dsimp only [twoFibreProductStack, StackInGroupoids.twoFiberProduct,
        TauCeti.Stack.twoFiberProduct, twoFibreProductCompMap,
        twoFibreProductPullbackMap, TauCeti.Stack.twoFiberProduct.snd, fMap]
      exact CategoricalPullback.mkIso xc.iso (Iso.refl _)
        (by erw [CategoryTheory.Functor.map_id, Category.comp_id]; rfl)
  have hpre_closed : IsClosed (g ⁻¹' (fPts '' C)) := by
    rw [hpre_eq]
    exact (hpUClosed _ (hC.preimage hvCont)).preimage hiUCont
  rw [← isOpen_compl_iff]
  have hcompl : (fPts '' C)ᶜ = g '' (g ⁻¹' (fPts '' C))ᶜ := by
    ext w
    constructor
    · intro hw
      obtain ⟨s, rfl⟩ := hgSurj w
      exact ⟨s, hw, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact hs
  rw [hcompl]
  exact hgOpen _ hpre_closed.isOpen_compl

end Helpers

end HodgeAtoms.Stack

end
