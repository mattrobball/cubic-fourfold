module

public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

lemma spaceRep_open_of_fullyFaithful
    {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (hFull : ∀ b : Scheme.{u}ᵒᵖ, (f.app ⟨b⟩).toFunctor.Full)
    (hFaith : ∀ b : Scheme.{u}ᵒᵖ, (f.app ⟨b⟩).toFunctor.Faithful)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y)
    (W : T.Opens)
    (hMem : ∀ (V : Scheme.{u}) (g : V ⟶ T),
      (∃ z : X.toSchPseudofunctor.obj ⟨op V⟩,
        Nonempty ((f.app ⟨op V⟩).toFunctor.obj z ≅ (t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩)) ↔
      ∀ v : V, g v ∈ W.carrier) :
    ∃ (R : SpaceRep f t) (e : yoneda.obj W.toScheme ≅ R.space),
      e.hom ≫ R.toBase = yoneda.map W.ι := by
  have hEx : ∀ (b : Scheme.{u}ᵒᵖ) (g : b.unop ⟶ W.toScheme),
      ∃ z : X.toSchPseudofunctor.obj ⟨b⟩,
        Nonempty ((f.app ⟨b⟩).toFunctor.obj z ≅ (t.app ⟨b⟩).toFunctor.obj ⟨⟨g ≫ W.ι⟩⟩) := by
    intro b g
    exact (hMem b.unop (g ≫ W.ι)).mpr (fun v => by
      change W.ι (g v) ∈ W.carrier
      exact (g v).2)
  let zOf (b : Scheme.{u}ᵒᵖ) (g : b.unop ⟶ W.toScheme) : X.toSchPseudofunctor.obj ⟨b⟩ :=
    (hEx b g).choose
  let isoOf (b : Scheme.{u}ᵒᵖ) (g : b.unop ⟶ W.toScheme) :
      (f.app ⟨b⟩).toFunctor.obj (zOf b g) ≅ (t.app ⟨b⟩).toFunctor.obj ⟨⟨g ≫ W.ι⟩⟩ :=
    (hEx b g).choose_spec.some
  let mkPullIso {b : Scheme.{u}ᵒᵖ}
      {p₁ p₂ : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
      (e₁ : p₁.fst ≅ p₂.fst) (e₂ : p₁.snd ≅ p₂.snd)
      (hw : (f.app ⟨b⟩).toFunctor.map e₁.hom ≫ p₂.iso.hom =
        p₁.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map e₂.hom) : p₁ ≅ p₂ :=
    { hom := ⟨e₁.hom, e₂.hom, hw⟩
      inv := ⟨e₁.inv, e₂.inv, by
        have h1 := congrArg (fun m => (f.app ⟨b⟩).toFunctor.map e₁.inv ≫ m ≫ (t.app ⟨b⟩).toFunctor.map e₂.inv) hw
        simp only [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
          ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, Category.comp_id] at h1
        exact h1.symm⟩
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  let eqF (b : Scheme.{u}ᵒᵖ) :
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W.toScheme)).obj ⟨b⟩ ⥤
      Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun g =>
        { fst := zOf b g.down.as
          snd := ⟨⟨g.down.as ≫ W.ι⟩⟩
          iso := isoOf b g.down.as }
      map := fun {g₁ g₂} k => by
        have h : g₁ = g₂ :=
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.toScheme) b).injective
            (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W.toScheme) k)
        exact eqToHom (congrArg (fun g =>
          (⟨zOf b g.down.as, ⟨⟨g.down.as ≫ W.ι⟩⟩, isoOf b g.down.as⟩ :
            Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) h)
      map_id := fun _ => by simp
      map_comp := fun _ _ => by simp }
  have hFaithEq : ∀ b, (eqF b).Faithful := fun b =>
    ⟨fun {g₁ g₂} {k₁ k₂} _ => by cases b; exact Subsingleton.elim k₁ k₂⟩
  have hFullEq : ∀ b, (eqF b).Full := fun b => by
    refine ⟨fun {g₁ g₂} φ => ?_⟩
    have hsnd : g₁.down.as ≫ W.ι = g₂.down.as ≫ W.ι :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) φ.snd
    have hg : g₁ = g₂ := by
      rcases g₁ with ⟨⟨a₁⟩⟩
      rcases g₂ with ⟨⟨a₂⟩⟩
      have ha : a₁ = a₂ := (AlgebraicGeometry.IsOpenImmersion.mono W.ι).right_cancellation _ _ hsnd
      subst ha; rfl
    subst hg
    refine ⟨𝟙 g₁, ?_⟩
    have : (f.app ⟨b⟩).toFunctor.Faithful := hFaith b
    have hsndEq : ∀ {x y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩} (m₁ m₂ : x ⟶ y),
        m₁ = m₂ := by
      intro x y m₁ m₂
      have h : ∀ (a b' : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩)
          (u v : a ⟶ b'), u = v := fun a b' u v => by cases b; exact Subsingleton.elim u v
      exact h x y m₁ m₂
    have hsndId : φ.snd = 𝟙 _ := hsndEq _ _
    have hfst : φ.fst = 𝟙 (zOf b g₁.down.as) := by
      apply (f.app ⟨b⟩).toFunctor.map_injective
      have hw := φ.w
      rw [hsndId, CategoryTheory.Functor.map_id, Category.comp_id] at hw
      rw [CategoryTheory.Functor.map_id]
      exact (cancel_mono (isoOf b g₁.down.as).hom).mp (hw.trans (Category.id_comp _).symm)
    ext
    · simpa [eqF] using hfst.symm
    · exact hsndEq _ _
  have hEssEq : ∀ b, (eqF b).EssSurj := fun b => by
    refine ⟨fun p => ?_⟩
    have : (f.app ⟨b⟩).toFunctor.Full := hFull b
    have : (f.app ⟨b⟩).toFunctor.Faithful := hFaith b
    let a : b.unop ⟶ T := p.snd.down.as
    have hRange : Set.range a ⊆ Set.range W.ι := by
      rintro _ ⟨v, rfl⟩
      have hv : a v ∈ W.carrier := (hMem b.unop a).mp ⟨p.fst, ⟨p.iso⟩⟩ v
      simpa [Scheme.Opens.range_ι] using hv
    let g : b.unop ⟶ W.toScheme := IsOpenImmersion.lift W.ι a hRange
    have hg : g ≫ W.ι = a := IsOpenImmersion.lift_fac W.ι a hRange
    let sndObj : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨g ≫ W.ι⟩⟩
    have hSnd : sndObj = p.snd := ULift.ext (Discrete.ext hg)
    let eSnd : sndObj ≅ p.snd :=
      eqToIso (C := (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) hSnd
    let isoImg : (f.app ⟨b⟩).toFunctor.obj (zOf b g) ≅ (f.app ⟨b⟩).toFunctor.obj p.fst :=
      isoOf b g ≪≫ (t.app ⟨b⟩).toFunctor.mapIso eSnd ≪≫ p.iso.symm
    let φ : zOf b g ≅ p.fst :=
      (Functor.FullyFaithful.ofFullyFaithful (f.app ⟨b⟩).toFunctor).preimageIso isoImg
    have hφ : (f.app ⟨b⟩).toFunctor.map φ.hom = isoImg.hom :=
      (Functor.FullyFaithful.ofFullyFaithful (f.app ⟨b⟩).toFunctor).map_preimage isoImg.hom
    refine ⟨⟨⟨g⟩⟩, ⟨mkPullIso φ eSnd ?_⟩⟩
    change (f.app ⟨b⟩).toFunctor.map φ.hom ≫ p.iso.hom =
      (isoOf b g).hom ≫ (t.app ⟨b⟩).toFunctor.map eSnd.hom
    rw [hφ]
    simp [isoImg, Category.assoc]; rfl
  have hIsEq : ∀ b, (eqF b).IsEquivalence := fun b =>
    { faithful := hFaithEq b, full := hFullEq b, essSurj := hEssEq b }
  let hNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W.toScheme)).map u.toLoc).toFunctor ⋙ eqF b' ≅
        eqF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u := fun {b b'} u => by
    have : (f.app ⟨b'⟩).toFunctor.Full := hFull b'
    have : (f.app ⟨b'⟩).toFunctor.Faithful := hFaith b'
    refine NatIso.ofComponents (fun g => ?_) (fun {g₁ g₂} k => ?_)
    · let lhs := (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W.toScheme)).map u.toLoc).toFunctor ⋙ eqF b').obj g
      let rhs := (eqF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj g
      have hSnd : lhs.snd = rhs.snd :=
        ULift.ext (Discrete.ext (Category.assoc u.unop g.down.as W.ι))
      let isoImg : (f.app ⟨b'⟩).toFunctor.obj lhs.fst ≅ (f.app ⟨b'⟩).toFunctor.obj rhs.fst :=
        lhs.iso ≪≫ (t.app ⟨b'⟩).toFunctor.mapIso (eqToIso hSnd) ≪≫ rhs.iso.symm
      let φ : lhs.fst ≅ rhs.fst :=
        (Functor.FullyFaithful.ofFullyFaithful (f.app ⟨b'⟩).toFunctor).preimageIso isoImg
      have hφ : (f.app ⟨b'⟩).toFunctor.map φ.hom = isoImg.hom :=
        (Functor.FullyFaithful.ofFullyFaithful (f.app ⟨b'⟩).toFunctor).map_preimage isoImg.hom
      exact mkPullIso φ (eqToIso hSnd) (by
        change (f.app ⟨b'⟩).toFunctor.map φ.hom ≫ rhs.iso.hom =
          lhs.iso.hom ≫ (t.app ⟨b'⟩).toFunctor.map (eqToIso hSnd).hom
        rw [hφ]
        simp [isoImg, Category.assoc])
    · have h : g₁ = g₂ :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W.toScheme) b).injective
          (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W.toScheme) k)
      subst h
      have hk : k = 𝟙 g₁ := by cases b; exact Subsingleton.elim _ _
      subst hk
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
  let R : SpaceRep f t :=
    { space := yoneda.obj W.toScheme
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj W.toScheme
      equiv := eqF
      isEquivalence := hIsEq
      naturality := fun u => hNat u }
  refine ⟨R, Iso.refl _, ?_⟩
  ext b g
  rfl


end HodgeAtoms.Stack
