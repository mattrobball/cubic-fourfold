module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Along a morphism of stacks in groupoids with faithful total functor, a presheaf of lifts is a
sheaf on the big fppf site of the target. -/
@[blueprint "stack_fibre_lift_presheaf_sheaf"]
theorem isSheaf_fibreLifts {V Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom V Y)
    [(Pseudofunctor.CoGrothendieck.map g).Faithful]
    (Q : Y.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type (u + 1))
    (cls : ∀ (v : V.toSchPseudofunctor.CoGrothendieck) (w : Y.toSchPseudofunctor.CoGrothendieck),
      ((Pseudofunctor.CoGrothendieck.map g).obj v ≅ w) → Q.obj (op w))
    (hsurj : ∀ (w : Y.toSchPseudofunctor.CoGrothendieck) (x : Q.obj (op w)),
      ∃ (v : V.toSchPseudofunctor.CoGrothendieck)
        (β : (Pseudofunctor.CoGrothendieck.map g).obj v ≅ w), cls v w β = x)
    (hmap : ∀ (w w' : Y.toSchPseudofunctor.CoGrothendieck) (k : w' ⟶ w)
      (v : V.toSchPseudofunctor.CoGrothendieck)
      (β : (Pseudofunctor.CoGrothendieck.map g).obj v ≅ w)
      (v' : V.toSchPseudofunctor.CoGrothendieck)
      (β' : (Pseudofunctor.CoGrothendieck.map g).obj v' ≅ w'),
      Q.map k.op (cls v w β) = cls v' w' β' ↔
        ∃ m : v' ⟶ v, (Pseudofunctor.CoGrothendieck.map g).map m ≫ β.hom = β'.hom ≫ k) :
    Presieve.IsSheaf
      ((Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology) Q := by
  let K := V.toSchPseudofunctor
  let H := Y.toSchPseudofunctor
  have hH : IsGroupoidValued H := Y.isGroupoid
  have : ∀ S, IsGroupoid (H.obj S) := fun S =>
    inferInstanceAs (IsGroupoid (Y.toSchPseudofunctor.obj S))
  have : ∀ S, IsGroupoid (K.obj S) := fun S =>
    inferInstanceAs (IsGroupoid (V.toSchPseudofunctor.obj S))
  let p : K.CoGrothendieck ⥤ H.CoGrothendieck := Pseudofunctor.CoGrothendieck.map g
  have : p.Faithful := inferInstanceAs (Pseudofunctor.CoGrothendieck.map g).Faithful
  -- the vertical arrows and the images of arrows, over explicit objects
  let v : ∀ (T : Scheme.{u}) {c d : H.obj ⟨op T⟩}, (c ⟶ d) →
      ((⟨T, c⟩ : H.CoGrothendieck) ⟶ ⟨T, d⟩) :=
    fun T _ _ l => (Pseudofunctor.CoGrothendieck.ι H T).map l
  let q : ∀ {R T : Scheme.{u}} (h : R ⟶ T) {a : K.obj ⟨op R⟩} {a' : K.obj ⟨op T⟩},
      (a ⟶ (K.map h.op.toLoc).toFunctor.obj a') →
      ((⟨R, (g.app ⟨op R⟩).toFunctor.obj a⟩ : H.CoGrothendieck) ⟶
        ⟨T, (g.app ⟨op T⟩).toFunctor.obj a'⟩) :=
    fun {R T} h {a a'} m =>
      ⟨h, (g.app ⟨op R⟩).toFunctor.map m ≫ (g.naturality h.op.toLoc).hom.toNatTrans.app a'⟩
  have comp_v : ∀ {R T : Scheme.{u}} (f : R ⟶ T) {c : H.obj ⟨op R⟩} {d d' : H.obj ⟨op T⟩}
      (m : c ⟶ (H.map f.op.toLoc).toFunctor.obj d) (l : d ⟶ d'),
      (⟨f, m⟩ : (⟨R, c⟩ : H.CoGrothendieck) ⟶ ⟨T, d⟩) ≫ v T l =
        ⟨f, m ≫ (H.map f.op.toLoc).toFunctor.map l⟩ := by
    intro R T f c d d' m l
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id f) ?_
    change m ≫ (H.map f.op.toLoc).toFunctor.map (l ≫ (H.mapId ⟨op T⟩).inv.toNatTrans.app d') ≫
      (H.mapComp (𝟙 (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)) f.op.toLoc).inv.toNatTrans.app d' = _
    rw [Pseudofunctor.mapComp_id_left_inv_app, Functor.map_comp, Category.assoc,
      ← Functor.map_comp_assoc (H.map f.op.toLoc).toFunctor
        ((H.mapId ⟨op T⟩).inv.toNatTrans.app d'), Cat.Hom.inv_hom_id_toNatTrans_app]
    simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.inv, Category.assoc]
    rw [PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
    simp
    rfl
  have v_comp_mk : ∀ {R T : Scheme.{u}} (f : R ⟶ T) {c c' : H.obj ⟨op R⟩} {d : H.obj ⟨op T⟩}
      (l : c ⟶ c') (m : c' ⟶ (H.map f.op.toLoc).toFunctor.obj d),
      v R l ≫ (⟨f, m⟩ : (⟨R, c'⟩ : H.CoGrothendieck) ⟶ ⟨T, d⟩) = ⟨f, l ≫ m⟩ := by
    intro R T f c c' d l m
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp f) ?_
    change (l ≫ (H.mapId ⟨op R⟩).inv.toNatTrans.app c') ≫
      (H.map (𝟙 (⟨op R⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))).toFunctor.map m ≫
      (H.mapComp f.op.toLoc (𝟙 (⟨op R⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))).inv.toNatTrans.app d = _
    have n := (H.mapId ⟨op R⟩).inv.toNatTrans.naturality m
    simp only [Cat.Hom.id_toFunctor, Functor.id_map] at n
    rw [Category.assoc, ← reassoc_of% n, Pseudofunctor.mapComp_id_right_inv_app,
      Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
    simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.inv, Category.assoc]
    rw [PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
    rfl
  have v_comp : ∀ (T : Scheme.{u}) {c d e : H.obj ⟨op T⟩} (l : c ⟶ d) (l' : d ⟶ e),
      v T l ≫ v T l' = v T (l ≫ l') :=
    fun T _ _ _ l l' => ((Pseudofunctor.CoGrothendieck.ι H T).map_comp l l').symm
  have v_inj : ∀ (T : Scheme.{u}) {c d : H.obj ⟨op T⟩} (l l' : c ⟶ d), v T l = v T l' →
      l = l' := by
    intro T c d l l' e
    have e' : (⟨𝟙 T, l ≫ (H.mapId ⟨op T⟩).inv.toNatTrans.app d⟩ :
        (⟨T, c⟩ : H.CoGrothendieck) ⟶ ⟨T, d⟩) =
        ⟨𝟙 T, l' ≫ (H.mapId ⟨op T⟩).inv.toNatTrans.app d⟩ := e
    have h' := congrArg (fun z => z ≫ (H.mapId ⟨op T⟩).hom.toNatTrans.app d)
      (eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj e').2)
    simpa using h'
  have q_v : ∀ {R T : Scheme.{u}} (h : R ⟶ T) {a : K.obj ⟨op R⟩} {a' : K.obj ⟨op T⟩}
      (m : a ⟶ (K.map h.op.toLoc).toFunctor.obj a') {d : H.obj ⟨op T⟩}
      (l : (g.app ⟨op T⟩).toFunctor.obj a' ⟶ d),
      q h m ≫ v T l = ⟨h, ((g.app ⟨op R⟩).toFunctor.map m ≫
        (g.naturality h.op.toLoc).hom.toNatTrans.app a') ≫
          (H.map h.op.toLoc).toFunctor.map l⟩ :=
    fun h _ _ _ _ l => comp_v h _ l
  have q_vert : ∀ (T : Scheme.{u}) {a a' : K.obj ⟨op T⟩} (l : a ⟶ a'),
      q (𝟙 T) (l ≫ (K.mapId ⟨op T⟩).inv.toNatTrans.app a') =
        v T ((g.app ⟨op T⟩).toFunctor.map l) := by
    intro T a a' l
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change (g.app ⟨op T⟩).toFunctor.map (l ≫ (K.mapId ⟨op T⟩).inv.toNatTrans.app a') ≫
      (g.naturality (𝟙 (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))).hom.toNatTrans.app a' =
      ((g.app ⟨op T⟩).toFunctor.map l ≫
        (H.mapId ⟨op T⟩).inv.toNatTrans.app ((g.app ⟨op T⟩).toFunctor.obj a')) ≫ eqToHom rfl
    rw [Pseudofunctor.StrongTrans.naturality_id_hom_app,
      ← Functor.map_comp_assoc (g.app ⟨op T⟩).toFunctor, Category.assoc,
      Cat.Hom.inv_hom_id_toNatTrans_app]
    simp; rfl
  have hvert : ∀ (T : Scheme.{u}) {a a' : K.obj ⟨op T⟩}
      (m : a ⟶ (K.map (𝟙 T).op.toLoc).toFunctor.obj a'),
      (m ≫ (K.mapId ⟨op T⟩).hom.toNatTrans.app a') ≫ (K.mapId ⟨op T⟩).inv.toNatTrans.app a' =
        m := by
    intro T a a' m
    exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·)
      (((Cat.Hom.toNatIso (K.mapId ⟨op T⟩)).app a').hom_inv_id)).trans (Category.comp_id m))
  have q_vert' : ∀ (T : Scheme.{u}) {a a' : K.obj ⟨op T⟩}
      (m : a ⟶ (K.map (𝟙 T).op.toLoc).toFunctor.obj a'),
      q (𝟙 T) m = v T ((g.app ⟨op T⟩).toFunctor.map
        (m ≫ (K.mapId ⟨op T⟩).hom.toNatTrans.app a')) :=
    fun T _ _ m => (congrArg (q (𝟙 T)) (hvert T m).symm).trans (q_vert T _)
  have q_inj : ∀ {R T : Scheme.{u}} (h h' : R ⟶ T) {a : K.obj ⟨op R⟩} {a' : K.obj ⟨op T⟩}
      (m : a ⟶ (K.map h.op.toLoc).toFunctor.obj a')
      (m' : a ⟶ (K.map h'.op.toLoc).toFunctor.obj a') {c : H.CoGrothendieck}
      (β : (⟨T, (g.app ⟨op T⟩).toFunctor.obj a'⟩ : H.CoGrothendieck) ⟶ c) [IsIso β],
      q h m ≫ β = q h' m' ≫ β →
        (⟨h, m⟩ : (⟨R, a⟩ : K.CoGrothendieck) ⟶ ⟨T, a'⟩) = ⟨h', m'⟩ :=
    fun h h' _ _ m m' _ β _ e => p.map_injective ((cancel_mono β).1 e)
  have q_comp : ∀ {R T W : Scheme.{u}} (h : R ⟶ T) (h' : T ⟶ W) {a : K.obj ⟨op R⟩}
      {a' : K.obj ⟨op T⟩} {a'' : K.obj ⟨op W⟩} (m : a ⟶ (K.map h.op.toLoc).toFunctor.obj a')
      (m' : a' ⟶ (K.map h'.op.toLoc).toFunctor.obj a''),
      q h m ≫ q h' m' = q (h ≫ h') (m ≫ (K.map h.op.toLoc).toFunctor.map m' ≫
        (K.mapComp h'.op.toLoc h.op.toLoc).inv.toNatTrans.app a'') :=
    fun {R T W} h h' {a a' a''} m m' =>
      (p.map_comp (⟨h, m⟩ : (⟨R, a⟩ : K.CoGrothendieck) ⟶ ⟨T, a'⟩)
        (⟨h', m'⟩ : (⟨T, a'⟩ : K.CoGrothendieck) ⟶ ⟨W, a''⟩)).symm
  have ηinj : ∀ (T : Scheme.{u}) {a a' : K.obj ⟨op T⟩} (l l' : a ⟶ a'),
      (g.app ⟨op T⟩).toFunctor.map l = (g.app ⟨op T⟩).toFunctor.map l' → l = l' := by
    intro T a a' l l' h
    have e := q_inj (𝟙 T) (𝟙 T) (l ≫ (K.mapId ⟨op T⟩).inv.toNatTrans.app a')
      (l' ≫ (K.mapId ⟨op T⟩).inv.toNatTrans.app a') (𝟙 _) (by rw [q_vert, q_vert, h])
    have h' := congrArg (fun z => z ≫ (K.mapId ⟨op T⟩).hom.toNatTrans.app a')
      (eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj e).2)
    simpa using h'
  -- the lift classes, over explicit objects
  let cl : ∀ (T : Scheme.{u}) (a : K.obj ⟨op T⟩) (c : H.obj ⟨op T⟩),
      ((⟨T, (g.app ⟨op T⟩).toFunctor.obj a⟩ : H.CoGrothendieck) ≅ ⟨T, c⟩) →
      Q.obj (op (⟨T, c⟩ : H.CoGrothendieck)) :=
    fun T a c β => cls (⟨T, a⟩ : K.CoGrothendieck) (⟨T, c⟩ : H.CoGrothendieck) β
  have hmap' : ∀ {T T' : Scheme.{u}} (c : H.obj ⟨op T⟩) (c' : H.obj ⟨op T'⟩)
      (k : (⟨T', c'⟩ : H.CoGrothendieck) ⟶ ⟨T, c⟩) (a : K.obj ⟨op T⟩) (a' : K.obj ⟨op T'⟩)
      (β : (⟨T, (g.app ⟨op T⟩).toFunctor.obj a⟩ : H.CoGrothendieck) ≅ ⟨T, c⟩)
      (β' : (⟨T', (g.app ⟨op T'⟩).toFunctor.obj a'⟩ : H.CoGrothendieck) ≅ ⟨T', c'⟩),
      Q.map k.op (cls ⟨T, a⟩ ⟨T, c⟩ β) = cls ⟨T', a'⟩ ⟨T', c'⟩ β' ↔
        ∃ (h : T' ⟶ T) (m : a' ⟶ (K.map h.op.toLoc).toFunctor.obj a),
          q h m ≫ β.hom = β'.hom ≫ k := by
    intro T T' c c' k a a' β β'
    refine (hmap (⟨T, c⟩ : H.CoGrothendieck) ⟨T', c'⟩ k (⟨T, a⟩ : K.CoGrothendieck) β
      (⟨T', a'⟩ : K.CoGrothendieck) β').trans ⟨?_, ?_⟩
    · rintro ⟨⟨h, m⟩, e⟩
      exact ⟨h, m, e⟩
    · rintro ⟨h, m, e⟩
      exact ⟨⟨h, m⟩, e⟩
  -- lifts normalised to the identity of the underlying scheme
  have hN : ∀ (T : Scheme.{u}) (c : H.obj ⟨op T⟩) (z : Q.obj (op ⟨T, c⟩)),
      ∃ (a : K.obj ⟨op T⟩) (α : (g.app ⟨op T⟩).toFunctor.obj a ⟶ c)
        (β : (⟨T, (g.app ⟨op T⟩).toFunctor.obj a⟩ : H.CoGrothendieck) ≅ ⟨T, c⟩),
        β.hom = v T α ∧ cl T a c β = z := by
    intro T c z
    obtain ⟨v₀, β, hv⟩ := hsurj _ z
    let βb : v₀.base ≅ T := (Pseudofunctor.CoGrothendieck.forget H).mapIso β
    let i : T ⟶ v₀.base := βb.inv
    let a : K.obj ⟨op T⟩ := (K.map i.op.toLoc).toFunctor.obj v₀.fiber
    let m : (⟨T, a⟩ : K.CoGrothendieck) ⟶ v₀ := ⟨i, 𝟙 _⟩
    have : IsIso m := by
      have := V.isFiberedInGroupoids
      have : (Pseudofunctor.CoGrothendieck.forget K).IsHomLift i m :=
        IsHomLift.map (Pseudofunctor.CoGrothendieck.forget K) m
      have := Functor.IsFiberedInGroupoids.isStronglyCartesian
        (p := Pseudofunctor.CoGrothendieck.forget K) i m
      have hi : IsIso i := βb.isIso_inv
      exact Functor.IsStronglyCartesian.isIso_of_base_isIso
        (Pseudofunctor.CoGrothendieck.forget K) i m
    let b : (⟨T, (g.app ⟨op T⟩).toFunctor.obj a⟩ : H.CoGrothendieck) ≅ ⟨T, c⟩ :=
      p.mapIso (asIso m) ≪≫ β
    have hb : b.hom.base = 𝟙 T := βb.inv_hom_id
    obtain ⟨α, hα⟩ : ∃ α, b.hom = v T α := by
      obtain ⟨α, hα⟩ : ∃ α, v T α = b.hom := by
        generalize b.hom = w at hb ⊢
        obtain ⟨wb, wf⟩ := w
        change wb = 𝟙 T at hb
        subst hb
        refine ⟨wf ≫ (H.mapId ⟨op T⟩).hom.toNatTrans.app c,
          Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_⟩
        change (wf ≫ (H.mapId ⟨op T⟩).hom.toNatTrans.app c) ≫
          (H.mapId ⟨op T⟩).inv.toNatTrans.app c = wf ≫ eqToHom rfl
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (wf ≫ ·)
          (((Cat.Hom.toNatIso (H.mapId ⟨op T⟩)).app c).hom_inv_id)).trans ?_
        rw [eqToHom_refl]
        rfl
      exact ⟨α, hα.symm⟩
    refine ⟨a, α, b, hα, ?_⟩
    have e := (hmap _ _ (𝟙 _) v₀ β ⟨T, a⟩ b).2 ⟨m, (Category.comp_id b.hom).symm⟩
    rw [op_id, Functor.map_id_apply, hv] at e
    exact e.symm
  change Presieve.IsSheaf (Precoverage.comap (Pseudofunctor.CoGrothendieck.forget H)
    Scheme.fppfTopology.toPrecoverage).toGrothendieck Q
  rw [Precoverage.isSheaf_toGrothendieck_iff]
  intro Z W₀ a₀ R hR
  have key : ∀ (T₀ : Scheme.{u}) (b : H.obj ⟨op T₀⟩)
      (T : Sieve (⟨T₀, b⟩ : H.CoGrothendieck)),
      T.functorPushforward (Pseudofunctor.CoGrothendieck.forget H) ∈
        Scheme.fppfTopology T₀ → Presieve.IsSheafFor Q T.arrows := by
    intro T₀ b T hT x hx
    let S : Sieve T₀ := T.functorPushforward (Pseudofunctor.CoGrothendieck.forget H)
    let ℓ : ∀ {R : Scheme.{u}} (r : R ⟶ T₀),
        (⟨R, (H.map r.op.toLoc).toFunctor.obj b⟩ : H.CoGrothendieck) ⟶ ⟨T₀, b⟩ :=
      fun r => ⟨r, 𝟙 _⟩
    have hℓ : ∀ {R : Scheme.{u}} (r : R ⟶ T₀), S r → T (ℓ r) := by
      intro R r hr
      obtain ⟨Y', t, c, ht, e⟩ := hr
      obtain ⟨d, -, hd⟩ := StackBigFlatSite.factor_over H hH (ℓ r) t c e.symm
      rw [← hd]
      exact T.downward_closed ht d
    have ℓcancel : ∀ {R W : Scheme.{u}} (r : R ⟶ T₀) {c : H.obj ⟨op W⟩}
        (w w' : (⟨W, c⟩ : H.CoGrothendieck) ⟶ ⟨R, (H.map r.op.toLoc).toFunctor.obj b⟩),
        w.base = w'.base → w ≫ ℓ r = w' ≫ ℓ r → w = w' := by
      intro R W r c w w' hb e
      obtain ⟨h, y⟩ := w
      obtain ⟨h', y'⟩ := w'
      change h = h' at hb
      subst hb
      have e' : y ≫ (H.map h.op.toLoc).toFunctor.map (𝟙 _) ≫
          (H.mapComp r.op.toLoc h.op.toLoc).inv.toNatTrans.app b =
          y' ≫ (H.map h.op.toLoc).toFunctor.map (𝟙 _) ≫
            (H.mapComp r.op.toLoc h.op.toLoc).inv.toNatTrans.app b :=
        eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj e).2
      have e'' := congrArg
        (fun z => z ≫ (H.mapComp r.op.toLoc h.op.toLoc).hom.toNatTrans.app b) e'
      have e₃ : y = y' := by simpa using e''
      rw [e₃]
    let f : ∀ r : S.arrows.category, r.obj.left ⟶ T₀ := fun r => r.obj.hom
    have hK := K.isStackFor' S hT
    rw [Pseudofunctor.isStackFor_iff] at hK
    have hH' := H.isStackFor' S hT
    rw [Pseudofunctor.isStackFor_iff] at hH'
    change (K.toDescentData f).IsEquivalence at hK
    change (H.toDescentData f).IsEquivalence at hH'
    -- separatedness
    have sep : ∀ y y' : Q.obj (op ⟨T₀, b⟩),
        (∀ {R : Scheme.{u}} (r : R ⟶ T₀), S r → Q.map (ℓ r).op y = Q.map (ℓ r).op y') →
          y = y' := by
      intro y y' h
      obtain ⟨a, α, β, hβ, hy⟩ := hN T₀ b y
      obtain ⟨a', α', β', hβ', hy'⟩ := hN T₀ b y'
      obtain ⟨ζ, hζ⟩ : ∃ ζ : (g.app ⟨op T₀⟩).toFunctor.obj a ⟶ (g.app ⟨op T₀⟩).toFunctor.obj a',
          ζ ≫ α' = α := ⟨α ≫ inv α', by simp⟩
      have loc : ∀ r : S.arrows.category,
          ∃ l : (K.map (f r).op.toLoc).toFunctor.obj a ⟶ (K.map (f r).op.toLoc).toFunctor.obj a',
            (g.app ⟨op r.obj.left⟩).toFunctor.map l ≫
                (g.naturality (f r).op.toLoc).hom.toNatTrans.app a' =
              (g.naturality (f r).op.toLoc).hom.toNatTrans.app a ≫
                (H.map (f r).op.toLoc).toFunctor.map ζ := by
        intro r
        have res : ∀ (a : K.obj ⟨op T₀⟩) (α : (g.app ⟨op T₀⟩).toFunctor.obj a ⟶ b)
            (β : (⟨T₀, (g.app ⟨op T₀⟩).toFunctor.obj a⟩ : H.CoGrothendieck) ≅ ⟨T₀, b⟩),
            β.hom = v T₀ α →
            ∃ γ : (⟨r.obj.left, (g.app ⟨op r.obj.left⟩).toFunctor.obj
                  ((K.map (f r).op.toLoc).toFunctor.obj a)⟩ : H.CoGrothendieck) ≅
                ⟨r.obj.left, (H.map (f r).op.toLoc).toFunctor.obj b⟩,
              γ.hom = v r.obj.left ((g.naturality (f r).op.toLoc).hom.toNatTrans.app a ≫
                  (H.map (f r).op.toLoc).toFunctor.map α) ∧
              Q.map (ℓ (f r)).op (cl T₀ a b β) =
                cl r.obj.left ((K.map (f r).op.toLoc).toFunctor.obj a)
                  ((H.map (f r).op.toLoc).toFunctor.obj b) γ := by
          intro a α β hβ
          have : IsIso α := inferInstance
          let γ : (⟨r.obj.left, (g.app ⟨op r.obj.left⟩).toFunctor.obj
                  ((K.map (f r).op.toLoc).toFunctor.obj a)⟩ : H.CoGrothendieck) ≅
                ⟨r.obj.left, (H.map (f r).op.toLoc).toFunctor.obj b⟩ :=
            (Pseudofunctor.CoGrothendieck.ι H r.obj.left).mapIso
              (asIso ((g.naturality (f r).op.toLoc).hom.toNatTrans.app a ≫
                (H.map (f r).op.toLoc).toFunctor.map α))
          refine ⟨γ, rfl, (hmap' _ _ (ℓ (f r)) _ _ β γ).2 ⟨f r, 𝟙 _, ?_⟩⟩
          rw [hβ]
          change q (f r) (𝟙 _) ≫ v T₀ α =
            v r.obj.left ((g.naturality (f r).op.toLoc).hom.toNatTrans.app a ≫
              (H.map (f r).op.toLoc).toFunctor.map α) ≫ ℓ (f r)
          rw [q_v, v_comp_mk, Category.comp_id]
          refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
          simp
        obtain ⟨γ, hγ, e⟩ := res a α β hβ
        obtain ⟨γ', hγ', e'⟩ := res a' α' β' hβ'
        have he := h (f r) r.property
        rw [← hy, ← hy', e, e'] at he
        have he' : Q.map (𝟙 (⟨r.obj.left, (H.map (f r).op.toLoc).toFunctor.obj b⟩ :
            H.CoGrothendieck)).op (cl _ _ _ γ') = cl _ _ _ γ := by
          rw [op_id, Functor.map_id_apply]
          exact he.symm
        obtain ⟨h₀, m, hm⟩ := (hmap' _ _ (𝟙 _) _ _ γ' γ).1 he'
        rw [Category.comp_id, hγ, hγ'] at hm
        have hmb : h₀ = 𝟙 r.obj.left := by
          have : h₀ ≫ 𝟙 r.obj.left = 𝟙 r.obj.left :=
            congrArg Pseudofunctor.CoGrothendieck.Hom.base hm
          simpa using this
        subst hmb
        have hm' := v_inj _ _ _ ((v_comp _ _ _).symm.trans
          ((congrArg (· ≫ v _ _) (q_vert' _ m).symm).trans hm))
        refine ⟨m ≫ (K.mapId ⟨op r.obj.left⟩).hom.toNatTrans.app _, ?_⟩
        apply (cancel_mono ((H.map (f r).op.toLoc).toFunctor.map α')).1
        rw [Category.assoc, Category.assoc, ← Functor.map_comp, hζ]
        exact hm'
      choose l hl using loc
      let ρ : (g.mapDescentData f).obj ((K.toDescentData f).obj a) ⟶
          (g.mapDescentData f).obj ((K.toDescentData f).obj a') :=
        (g.toDescentDataCompMapDescentDataIso f).hom.app a ≫ (H.toDescentData f).map ζ ≫
          (g.toDescentDataCompMapDescentDataIso f).inv.app a'
      have hρ : ∀ r, ρ.hom r = (g.app ⟨op r.obj.left⟩).toFunctor.map (l r) := by
        intro r
        change (g.naturality (f r).op.toLoc).hom.toNatTrans.app a ≫
          (H.map (f r).op.toLoc).toFunctor.map ζ ≫
            (g.naturality (f r).op.toLoc).inv.toNatTrans.app a' = _
        rw [← reassoc_of% (hl r), Cat.Hom.hom_inv_id_toNatTrans_app]
        exact Category.comp_id _
      have gen : ∀ {R T₁ T₂ : Scheme.{u}} (h₁ : R ⟶ T₁) (h₂ : R ⟶ T₂)
          {x₁ x₁' : K.obj ⟨op T₁⟩} {x₂ x₂' : K.obj ⟨op T₂⟩} (l₁ : x₁ ⟶ x₁') (l₂ : x₂ ⟶ x₂')
          (d : (K.map h₁.op.toLoc).toFunctor.obj x₁ ⟶ (K.map h₂.op.toLoc).toFunctor.obj x₂)
          (d' : (K.map h₁.op.toLoc).toFunctor.obj x₁' ⟶ (K.map h₂.op.toLoc).toFunctor.obj x₂')
          (σ₁ : (g.app ⟨op T₁⟩).toFunctor.obj x₁ ⟶ (g.app ⟨op T₁⟩).toFunctor.obj x₁')
          (σ₂ : (g.app ⟨op T₂⟩).toFunctor.obj x₂ ⟶ (g.app ⟨op T₂⟩).toFunctor.obj x₂'),
          σ₁ = (g.app ⟨op T₁⟩).toFunctor.map l₁ → σ₂ = (g.app ⟨op T₂⟩).toFunctor.map l₂ →
          (H.map h₁.op.toLoc).toFunctor.map σ₁ ≫ g.mapPullHom d' =
            g.mapPullHom d ≫ (H.map h₂.op.toLoc).toFunctor.map σ₂ →
          (K.map h₁.op.toLoc).toFunctor.map l₁ ≫ d' =
            d ≫ (K.map h₂.op.toLoc).toFunctor.map l₂ := by
        intro R T₁ T₂ h₁ h₂ x₁ x₁' x₂ x₂' l₁ l₂ d d' σ₁ σ₂ e₁ e₂ e
        subst e₁ e₂
        apply ηinj
        have e' : g.mapPullHom ((K.map h₁.op.toLoc).toFunctor.map l₁ ≫ d') =
            g.mapPullHom (d ≫ (K.map h₂.op.toLoc).toFunctor.map l₂) := by
          rw [Pseudofunctor.StrongTrans.mapPullHom_comp,
            Pseudofunctor.StrongTrans.mapPullHom_comp,
            Pseudofunctor.StrongTrans.mapPullHom_map, Pseudofunctor.StrongTrans.mapPullHom_map]
          exact e
        rw [Pseudofunctor.StrongTrans.mapPullHom_def,
          Pseudofunctor.StrongTrans.mapPullHom_def] at e'
        exact (cancel_mono _).1 ((cancel_epi _).1 e')
      let Λ : (K.toDescentData f).obj a ⟶ (K.toDescentData f).obj a' :=
        { hom := l
          comm := fun R w i₁ i₂ f₁ f₂ hf₁ hf₂ =>
            gen f₁ f₂ (l i₁) (l i₂) (((K.toDescentData f).obj a).hom w f₁ f₂ hf₁ hf₂)
              (((K.toDescentData f).obj a').hom w f₁ f₂ hf₁ hf₂) (ρ.hom i₁) (ρ.hom i₂)
              (hρ i₁) (hρ i₂) (ρ.comm w f₁ f₂ hf₁ hf₂) }
      let l₀ : a ⟶ a' := (K.toDescentData f).preimage Λ
      have hl₀ : ∀ r, (K.map (f r).op.toLoc).toFunctor.map l₀ = l r := fun r =>
        congrArg (fun m => Pseudofunctor.DescentData.Hom.hom m r)
          ((K.toDescentData f).map_preimage Λ)
      have hα : (g.app ⟨op T₀⟩).toFunctor.map l₀ ≫ α' = α := by
        have : (g.app ⟨op T₀⟩).toFunctor.map l₀ = ζ := by
          apply (H.toDescentData f).map_injective
          ext r
          change (H.map (f r).op.toLoc).toFunctor.map ((g.app ⟨op T₀⟩).toFunctor.map l₀) =
            (H.map (f r).op.toLoc).toFunctor.map ζ
          have n := (g.naturality (f r).op.toLoc).hom.toNatTrans.naturality l₀
          simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at n
          rw [hl₀, hl] at n
          exact ((cancel_epi _).1 n).symm
        rw [this, hζ]
      have e := (hmap' b b (𝟙 _) a' a β' β).2
        ⟨𝟙 T₀, l₀ ≫ (K.mapId ⟨op T₀⟩).inv.toNatTrans.app a', by
          rw [q_vert, Category.comp_id, hβ, hβ', v_comp, hα]⟩
      have e₀ : Q.map (𝟙 (⟨T₀, b⟩ : H.CoGrothendieck)).op (cl T₀ a' b β') = cl T₀ a' b β' := by
        rw [op_id, Functor.map_id_apply]
      exact hy.symm.trans (e.symm.trans (e₀.trans hy'))
    -- gluing
    have loc : ∀ r : S.arrows.category,
        ∃ (a : K.obj ⟨op r.obj.left⟩)
          (α : (g.app ⟨op r.obj.left⟩).toFunctor.obj a ⟶ (H.map (f r).op.toLoc).toFunctor.obj b)
          (β : (⟨r.obj.left, (g.app ⟨op r.obj.left⟩).toFunctor.obj a⟩ : H.CoGrothendieck) ≅
            ⟨r.obj.left, (H.map (f r).op.toLoc).toFunctor.obj b⟩),
          β.hom = v r.obj.left α ∧
            cl r.obj.left a ((H.map (f r).op.toLoc).toFunctor.obj b) β =
              x (ℓ (f r)) (hℓ (f r) r.property) :=
      fun r => hN _ _ _
    choose a α β hβ hcls using loc
    have hx' := Presieve.compatible_iff_sieveCompatible x |>.1 hx
    have res : ∀ (s r : S.arrows.category) (h : s.obj.left ⟶ r.obj.left), h ≫ f r = f s →
        ∃ (φ : a s ⟶ (K.map h.op.toLoc).toFunctor.obj (a r))
          (κ : (⟨s.obj.left, (H.map (f s).op.toLoc).toFunctor.obj b⟩ : H.CoGrothendieck) ⟶
            ⟨r.obj.left, (H.map (f r).op.toLoc).toFunctor.obj b⟩),
          κ.base = h ∧ κ ≫ ℓ (f r) = ℓ (f s) ∧ q h φ ≫ (β r).hom = (β s).hom ≫ κ := by
      intro s r h hh
      obtain ⟨κ, hκb, hκ⟩ := StackBigFlatSite.factor_over H hH (ℓ (f s)) (ℓ (f r)) h hh
      have e := hx' (ℓ (f r)) κ (hℓ (f r) r.property)
      have ex : ∀ (k : (⟨s.obj.left, (H.map (f s).op.toLoc).toFunctor.obj b⟩ :
          H.CoGrothendieck) ⟶ ⟨T₀, b⟩) (hk : T k), k = ℓ (f s) →
          x k hk = x (ℓ (f s)) (hℓ (f s) s.property) := by
        rintro k hk rfl
        rfl
      rw [ex _ _ hκ, ← hcls r, ← hcls s] at e
      obtain ⟨h₀, m, hm⟩ := (hmap' _ _ κ _ _ (β r) (β s)).1 e.symm
      have hmb : h₀ = h := by
        have e₀ := congrArg Pseudofunctor.CoGrothendieck.Hom.base hm
        rw [hβ r, hβ s] at e₀
        have e₁ : h₀ ≫ 𝟙 r.obj.left = 𝟙 s.obj.left ≫ κ.base := e₀
        rw [Category.comp_id, Category.id_comp] at e₁
        exact e₁.trans hκb
      subst hmb
      exact ⟨m, κ, hκb, hκ, hm⟩
    choose φ κ hκb hκ hφ using res
    have comp : ∀ (s r i : S.arrows.category) (h : s.obj.left ⟶ r.obj.left) (hh : h ≫ f r = f s)
        (h' : r.obj.left ⟶ i.obj.left) (hh' : h' ≫ f i = f r) (hc : (h ≫ h') ≫ f i = f s),
        φ s i (h ≫ h') hc = φ s r h hh ≫ (K.map h.op.toLoc).toFunctor.map (φ r i h' hh') ≫
          (K.mapComp h'.op.toLoc h.op.toLoc).inv.toNatTrans.app (a i) := by
      intro s r i h hh h' hh' hc
      have eκ : κ s r h hh ≫ κ r i h' hh' = κ s i (h ≫ h') hc := by
        refine ℓcancel (f i) _ _ ?_ (by rw [Category.assoc, hκ, hκ, hκ])
        change (κ s r h hh).base ≫ (κ r i h' hh').base = (κ s i (h ≫ h') hc).base
        rw [hκb, hκb, hκb]
      have e := q_inj (h ≫ h') (h ≫ h') (φ s r h hh ≫
          (K.map h.op.toLoc).toFunctor.map (φ r i h' hh') ≫
          (K.mapComp h'.op.toLoc h.op.toLoc).inv.toNatTrans.app (a i))
        (φ s i (h ≫ h') hc) (β i).hom (by
          rw [← q_comp, Category.assoc, hφ r i h' hh', ← Category.assoc, hφ s r h hh,
            Category.assoc, eκ, hφ s i])
      exact (eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj e).2).symm
    let s : ∀ {R : Scheme.{u}} (w : R ⟶ T₀), S w → S.arrows.category :=
      fun w hw => ⟨Over.mk w, hw⟩
    have mem : ∀ {R : Scheme.{u}} {w : R ⟶ T₀} {i : S.arrows.category} (h : R ⟶ i.obj.left),
        h ≫ f i = w → S w := fun {R w i} h hh => hh ▸ S.downward_closed i.property h
    have mc : ∀ {R' R T : Scheme.{u}} (h : R' ⟶ R) (w : R ⟶ T),
        K.mapComp' w.op.toLoc h.op.toLoc (w.op.toLoc ≫ h.op.toLoc) rfl =
          K.mapComp w.op.toLoc h.op.toLoc :=
      fun _ _ => Pseudofunctor.mapComp'_eq_mapComp _ _ _
    let D : K.DescentData f :=
      { obj := a
        hom := fun R w i₁ i₂ f₁ f₂ hf₁ hf₂ =>
          inv (φ (s w (mem f₁ hf₁)) i₁ f₁ hf₁) ≫ φ (s w (mem f₁ hf₁)) i₂ f₂ hf₂
        pullHom_hom := fun R' R h w w' hw i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ => by
          subst hgf₁ hgf₂ hw
          have hw : S w := mem f₁ hf₁
          have c₁ := comp (s (h ≫ w) (S.downward_closed hw h)) (s w hw) i₁ h rfl f₁ hf₁
            (by rw [Category.assoc, hf₁]; rfl)
          have c₂ := comp (s (h ≫ w) (S.downward_closed hw h)) (s w hw) i₂ h rfl f₂ hf₂
            (by rw [Category.assoc, hf₂]; rfl)
          rw [c₁, c₂]
          simp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
          simp only [mc]
          simp
        hom_self := fun R w i h hh => IsIso.inv_hom_id _
        hom_comp := fun R w i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ => by simp }
    let a₁ : K.obj ⟨op T₀⟩ := (K.toDescentData f).objPreimage D
    let e : (K.toDescentData f).obj a₁ ≅ D := (K.toDescentData f).objObjPreimageIso D
    have gen₂ : ∀ {R T₁ T₂ : Scheme.{u}} (h₁ : R ⟶ T₁) (h₂ : R ⟶ T₂) {x₀ : K.obj ⟨op R⟩}
        {x₁ : K.obj ⟨op T₁⟩} {x₂ : K.obj ⟨op T₂⟩}
        (d₁ : x₀ ⟶ (K.map h₁.op.toLoc).toFunctor.obj x₁)
        (d₂ : x₀ ⟶ (K.map h₂.op.toLoc).toFunctor.obj x₂)
        {y₁ : H.obj ⟨op T₁⟩} {y₂ : H.obj ⟨op T₂⟩}
        (σ₁ : (g.app ⟨op T₁⟩).toFunctor.obj x₁ ⟶ y₁)
        (σ₂ : (g.app ⟨op T₂⟩).toFunctor.obj x₂ ⟶ y₂)
        {z : H.obj ⟨op R⟩} (τ : (g.app ⟨op R⟩).toFunctor.obj x₀ ⟶ z)
        (μ₁ : z ≅ (H.map h₁.op.toLoc).toFunctor.obj y₁)
        (μ₂ : z ≅ (H.map h₂.op.toLoc).toFunctor.obj y₂),
        (g.app ⟨op R⟩).toFunctor.map d₁ ≫ (g.naturality h₁.op.toLoc).hom.toNatTrans.app x₁ ≫
            (H.map h₁.op.toLoc).toFunctor.map σ₁ = τ ≫ μ₁.hom →
        (g.app ⟨op R⟩).toFunctor.map d₂ ≫ (g.naturality h₂.op.toLoc).hom.toNatTrans.app x₂ ≫
            (H.map h₂.op.toLoc).toFunctor.map σ₂ = τ ≫ μ₂.hom →
        (H.map h₁.op.toLoc).toFunctor.map σ₁ ≫ μ₁.inv ≫ μ₂.hom =
          g.mapPullHom (inv d₁ ≫ d₂) ≫ (H.map h₂.op.toLoc).toFunctor.map σ₂ := by
      intro R T₁ T₂ h₁ h₂ x₀ x₁ x₂ d₁ d₂ y₁ y₂ σ₁ σ₂ z τ μ₁ μ₂ E₁ E₂
      rw [Pseudofunctor.StrongTrans.mapPullHom_def, Functor.map_comp, Functor.map_inv,
        ← cancel_epi ((g.app ⟨op R⟩).toFunctor.map d₁ ≫
          (g.naturality h₁.op.toLoc).hom.toNatTrans.app x₁)]
      simp only [Category.assoc, reassoc_of% E₁, Iso.hom_inv_id_assoc,
        Cat.Hom.hom_inv_id_toNatTrans_app_assoc, IsIso.hom_inv_id_assoc]
      exact E₂.symm
    have hαiso : ∀ r, IsIso (α r) := fun r =>
      IsGroupoid.all_isIso (C := H.obj ⟨op r.obj.left⟩) (α r)
    let αI : ∀ r : S.arrows.category, (g.app ⟨op r.obj.left⟩).toFunctor.obj (a r) ≅
        (H.map (f r).op.toLoc).toFunctor.obj b :=
      fun r => @asIso _ _ _ _ (α r) (hαiso r)
    let ψ : (g.mapDescentData f).obj D ≅ (H.toDescentData f).obj b :=
      Pseudofunctor.DescentData.isoMk αI
        (fun R w i₁ i₂ f₁ f₂ hf₁ hf₂ => by
          have hw : S w := mem f₁ hf₁
          have E : ∀ (i : S.arrows.category) (h : R ⟶ i.obj.left) (hh : h ≫ f i = w),
              (g.app ⟨op R⟩).toFunctor.map (φ (s w hw) i h hh) ≫
                (g.naturality h.op.toLoc).hom.toNatTrans.app (a i) ≫
                  (H.map h.op.toLoc).toFunctor.map (α i) =
              α (s w hw) ≫ (H.mapComp' (f i).op.toLoc h.op.toLoc w.op.toLoc
                (by rw [← hh]; rfl)).hom.toNatTrans.app b := by
            intro i h hh
            subst hh
            have eκ : κ (s _ hw) i h rfl = ⟨h, (H.mapComp' (f i).op.toLoc h.op.toLoc
                (h ≫ f i).op.toLoc rfl).hom.toNatTrans.app b⟩ := by
              refine ℓcancel (f i) _ _ (hκb (s _ hw) i h rfl) ?_
              rw [hκ]
              refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
              change 𝟙 _ = ((H.mapComp' (f i).op.toLoc h.op.toLoc
                  (h ≫ f i).op.toLoc rfl).hom.toNatTrans.app b ≫
                (H.map h.op.toLoc).toFunctor.map (𝟙 _) ≫
                (H.mapComp (f i).op.toLoc h.op.toLoc).inv.toNatTrans.app b) ≫ eqToHom rfl
              have mcH : H.mapComp' (f i).op.toLoc h.op.toLoc (h ≫ f i).op.toLoc rfl =
                  H.mapComp (f i).op.toLoc h.op.toLoc := Pseudofunctor.mapComp'_eq_mapComp _ _ _
              rw [mcH]
              simp
            have m := hφ (s _ hw) i h rfl
            rw [hβ i, hβ (s _ hw), eκ] at m
            exact (Category.assoc _ _ _).symm.trans
              (eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj
                ((q_v _ _ _).symm.trans (m.trans (v_comp_mk _ _ _)))).2)
          exact gen₂ f₁ f₂ _ _ (α i₁) (α i₂) (α (s w hw))
            ((Cat.Hom.toNatIso (H.mapComp' (f i₁).op.toLoc f₁.op.toLoc w.op.toLoc
              (by rw [← hf₁]; rfl))).app b)
            ((Cat.Hom.toNatIso (H.mapComp' (f i₂).op.toLoc f₂.op.toLoc w.op.toLoc
              (by rw [← hf₂]; rfl))).app b)
            (E i₁ f₁ hf₁) (E i₂ f₂ hf₂))
    let χ : (H.toDescentData f).obj ((g.app ⟨op T₀⟩).toFunctor.obj a₁) ≅
        (H.toDescentData f).obj b :=
      ((g.toDescentDataCompMapDescentDataIso f).symm.app a₁) ≪≫
        (g.mapDescentData f).mapIso e ≪≫ ψ
    let θ : (g.app ⟨op T₀⟩).toFunctor.obj a₁ ⟶ b := (H.toDescentData f).preimage χ.hom
    have hθ : ∀ r, (H.map (f r).op.toLoc).toFunctor.map θ =
        (g.naturality (f r).op.toLoc).inv.toNatTrans.app a₁ ≫
          (g.app ⟨op r.obj.left⟩).toFunctor.map (e.hom.hom r) ≫ α r := by
      intro r
      refine (congrArg (fun m => Pseudofunctor.DescentData.Hom.hom m r)
        ((H.toDescentData f).map_preimage χ.hom)).trans ?_
      simp [χ, ψ, αI]
      rfl
    let β₁ : (⟨T₀, (g.app ⟨op T₀⟩).toFunctor.obj a₁⟩ : H.CoGrothendieck) ≅ ⟨T₀, b⟩ :=
      (Pseudofunctor.CoGrothendieck.ι H T₀).mapIso (asIso θ)
    have hℓy : ∀ r : S.arrows.category,
        Q.map (ℓ (f r)).op (cl T₀ a₁ b β₁) = x (ℓ (f r)) (hℓ (f r) r.property) := by
      intro r
      rw [← hcls r]
      let ε : a r ⟶ (K.map (f r).op.toLoc).toFunctor.obj a₁ := e.inv.hom r
      refine (hmap' b _ (ℓ (f r)) a₁ (a r) β₁ (β r)).2 ⟨f r, ε, ?_⟩
      rw [hβ r]
      change q (f r) ε ≫ v T₀ θ = v r.obj.left (α r) ≫ ℓ (f r)
      refine (q_v (f r) ε θ).trans (Eq.trans ?_ (v_comp_mk (f r) (α r) (𝟙 _)).symm)
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      have inv_e : ε ≫ e.hom.hom r = 𝟙 _ :=
        congrArg (fun m => Pseudofunctor.DescentData.Hom.hom m r) e.inv_hom_id
      rw [hθ]
      simp
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ α r) (((g.app _).toFunctor.map_comp _ _).symm.trans
          ((congrArg (g.app _).toFunctor.map inv_e).trans
            ((g.app _).toFunctor.map_id _)))).trans (Category.id_comp _))
    refine ⟨cl T₀ a₁ b β₁, fun W t ht => ?_,
      fun y hy => sep _ _ fun {R} r hr => (hy (ℓ r) (hℓ r hr)).trans (hℓy (s r hr)).symm⟩
    let t₀ : W.base ⟶ T₀ := t.base
    obtain ⟨d, -, hd⟩ := StackBigFlatSite.factor_over H hH t (ℓ t₀) (𝟙 _) (Category.id_comp _)
    have hS : S t₀ := ⟨W, t, 𝟙 _, ht, (Category.id_comp _).symm⟩
    have e₁ := hx' (ℓ t₀) d (hℓ _ hS)
    have ex : ∀ (k : W ⟶ ⟨T₀, b⟩) (hk : T k), k = t → x k hk = x t ht := by
      rintro k hk rfl
      rfl
    have e₂ : Q.map (ℓ t₀).op (cl T₀ a₁ b β₁) = x (ℓ t₀) (hℓ t₀ hS) := hℓy (s t₀ hS)
    rw [ex _ _ hd, ← e₂] at e₁
    rw [e₁, ← hd, op_comp, Functor.map_comp_apply]
  exact key W₀.base W₀.fiber _ (by
    rw [StackBigFlatSite.forget_pullback_pushforward H hH]
    apply Scheme.fppfTopology.pullback_stable
    simp only [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
      Sieve.generate_map_eq_functorPushforward] at hR
    exact hR)

end HodgeAtoms.Stack
