module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

/-!
# An étale atlas of a stack is an atlas of its whole closed substack
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `X` be a stack over a scheme `B` and `I` an integral closed substack of `X` that is all of
`X`. Every representable étale surjective morphism `h_U ⟶ X` from a scheme gives a representable
étale surjective morphism `h_U ⟶ I`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_local_dvr.whole_atlas"]
theorem whole_atlas {B : Scheme.{u}} (X : StackOver B) (I : IntegralClosedSubstack X)
    (hI : I.W.objects.prop = ⊤) (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X.X)
    (hpe : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hps : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    ∃ p' : StackInGroupoids.Hom (schemeStack U) I.W.toStack,
      IsRepresentableWith (HoldsViaSome @Etale) p' ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p' := by
  let P : X.X.toSchPseudofunctor.ObjectProperty := I.W.objects
  have : P.IsClosedUnderMapObj := I.W.isClosedUnderMapObj
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : (schemeStack U).toSchPseudofunctor.obj T),
      I.W.objects.prop T ((p.app T).toFunctor.obj w) := by
    intro T w
    rw [hI]
    trivial
  let p' : StackInGroupoids.Hom (schemeStack U) I.W.toStack := I.W.lift p hmem
  let p'₀ : (schemeStack U).toSchPseudofunctor.StrongTrans P.fullsubcategory := p'
  have liftRep : ∀ (Q : BaseHomProperty.{u}),
      IsRepresentableWith Q p → IsRepresentableWith Q p' := by
    intro Q hpQ
    refine ⟨hpQ.1, I.W.toStack.isGroupoid, ?_⟩
    intro T t'
    let t'₀ : (schemeStack T).toSchPseudofunctor.StrongTrans P.fullsubcategory := t'
    let t : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.vcomp t'₀ P.ι
    obtain ⟨R, hR⟩ := hpQ.2.2 T t
    let Φ : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (p'₀.app ⟨b⟩).toFunctor (t'₀.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun z =>
          { fst := z.fst
            snd := z.snd
            iso := (P.prop ⟨b⟩).fullyFaithfulι.preimageIso z.iso }
        map := fun g =>
          { fst := g.fst
            snd := g.snd
            w := by
              apply (P.prop ⟨b⟩).fullyFaithfulι.map_injective
              erw [Functor.map_comp, Functor.map_comp]
              exact g.w }
        map_id := fun _ => by ext <;> rfl
        map_comp := fun _ _ => by ext <;> rfl }
    let Ψ : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback (p'₀.app ⟨b⟩).toFunctor (t'₀.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun z =>
          { fst := z.fst
            snd := z.snd
            iso := (P.prop ⟨b⟩).ι.mapIso z.iso }
        map := fun g =>
          { fst := g.fst
            snd := g.snd
            w := by
              have hw := congrArg (P.prop ⟨b⟩).ι.map g.w
              erw [Functor.map_comp, Functor.map_comp] at hw
              exact hw }
        map_id := fun _ => by ext <;> rfl
        map_comp := fun _ _ => by ext <;> rfl }
    have hΦ_eq : ∀ b : Scheme.{u}ᵒᵖ, (Φ b).IsEquivalence := by
      intro b
      let e : Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
          Limits.CategoricalPullback (p'₀.app ⟨b⟩).toFunctor (t'₀.app ⟨b⟩).toFunctor :=
        { functor := Φ b
          inverse := Ψ b
          unitIso := NatIso.ofComponents (fun z =>
            Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
              erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
                CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
              rfl))
            (fun g => by ext <;> simp [Φ, Ψ])
          counitIso := NatIso.ofComponents (fun z =>
            Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
              erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
                CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
              apply (P.prop ⟨b⟩).fullyFaithfulι.map_injective
              rfl))
            (fun g => by ext <;> simp [Φ, Ψ])
          functor_unitIso_comp := fun z => by ext <;> simp [Φ, Ψ] }
      exact e.isEquivalence_functor
    have hΦ_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t u ⋙ Φ b' ≅ Φ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p'₀ t'₀ u := by
      intro b b' u
      refine NatIso.ofComponents (fun z =>
        Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        apply (P.prop ⟨b'⟩).fullyFaithfulι.map_injective
        change (P.prop ⟨b'⟩).ι.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p'₀ t'₀ u).obj ((Φ b).obj z)).iso.hom =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t u).obj z).iso.hom
        have hLHS : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p'₀ t'₀ u).obj ((Φ b).obj z)).iso.hom =
            (p'₀.naturality u.toLoc).hom.toNatTrans.app z.fst ≫
              (P.fullsubcategory.map u.toLoc).toFunctor.map ((Φ b).obj z).iso.hom ≫
              (t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd := by
          rfl
        have hRHS : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t u).obj z).iso.hom =
            (p.naturality u.toLoc).hom.toNatTrans.app z.fst ≫
              (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app z.snd := by
          rfl
        rw [hLHS, hRHS]
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        have hp_nat : (P.prop ⟨b'⟩).ι.map ((p'₀.naturality u.toLoc).hom.toNatTrans.app z.fst) =
            (p.naturality u.toLoc).hom.toNatTrans.app z.fst := rfl
        have hmap_iso : (P.prop ⟨b'⟩).ι.map
            ((P.fullsubcategory.map u.toLoc).toFunctor.map ((Φ b).obj z).iso.hom) =
            (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom := rfl
        have ht_hom : (t.naturality u.toLoc).hom.toNatTrans.app z.snd =
            (P.prop ⟨b'⟩).ι.map ((t'₀.naturality u.toLoc).hom.toNatTrans.app z.snd) := by
          simp only [t, Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
            Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
            Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
          simp
          change (P.prop ⟨b'⟩).ι.map ((t'₀.naturality u.toLoc).hom.toNatTrans.app z.snd) ≫
            𝟙 _ = _
          exact Category.comp_id _
        have ht_nat : (P.prop ⟨b'⟩).ι.map ((t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd) =
            (t.naturality u.toLoc).inv.toNatTrans.app z.snd := by
          have h1 : (t'₀.naturality u.toLoc).hom.toNatTrans.app z.snd ≫
              (t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd = 𝟙 _ := by simp
          have h2 : (t.naturality u.toLoc).inv.toNatTrans.app z.snd ≫
              (t.naturality u.toLoc).hom.toNatTrans.app z.snd = 𝟙 _ := by simp
          have hinv : (t.naturality u.toLoc).hom.toNatTrans.app z.snd ≫
              (P.prop ⟨b'⟩).ι.map ((t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd) = 𝟙 _ := by
            rw [ht_hom]
            exact (CategoryTheory.Functor.map_comp (P.prop ⟨b'⟩).ι
              ((t'₀.naturality u.toLoc).hom.toNatTrans.app z.snd)
              ((t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd)).symm.trans
              (by erw [h1]; exact CategoryTheory.Functor.map_id (P.prop ⟨b'⟩).ι _)
          rw [← Category.id_comp ((P.prop ⟨b'⟩).ι.map
            ((t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd))]
          erw [← h2, Category.assoc, hinv, Category.comp_id]
        erw [hp_nat, hmap_iso, ht_nat]
        rfl
      · intro z₁ z₂ g
        ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
    let R' : SpaceRep p' t' :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ Φ b
        isEquivalence := fun b =>
          haveI := R.isEquivalence b
          haveI := hΦ_eq b
          inferInstanceAs ((R.equiv b ⋙ Φ b).IsEquivalence)
        naturality := fun {b b'} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) (Φ b') ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b) (hΦ_nat u) ≪≫
            (Functor.associator _ _ _).symm }
    refine ⟨R', ?_⟩
    have hbase : R'.toBase = R.toBase := by
      ext b x
      rfl
    rw [hbase]
    exact hR
  exact ⟨p', liftRep _ hpe, liftRep _ hps⟩

end HodgeAtoms.Stack.IntegralSubstack
