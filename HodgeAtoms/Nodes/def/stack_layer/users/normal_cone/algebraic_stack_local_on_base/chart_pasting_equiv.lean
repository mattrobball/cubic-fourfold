module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Bicategory Opposite

universe u₁ v₁ v w

open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Pasting law for the local diagonal chart, for pseudofunctors. Let `C` be a category with
objects in universe `u₁` and morphisms in universe `v₁`, and let `X`, `E'`, `hU`, `hV`, `hW` and
`hT` be pseudofunctors from `Cᵒᵖ` (as a locally discrete bicategory) to the bicategory of
categories, with morphisms in universe `v` and objects in universe `max v w`. Let `π' : E' ⟶ X`,
`vi : hV ⟶ X`, `w : hU ⟶ E'`, `t : hT ⟶ E'`, `q : hW ⟶ hT` and `r : hW ⟶ hV` be strong
transformations, and let the invertible modification `κ : (q ≫ t) ≫ π' ≅ r ≫ vi` exhibit `q ≫ t`
as compatible over `X` with `r`. Write `A = E' ×_X hV` for the 2-fibre product of `π'` and `vi`,
and `a : hW ⟶ A` for the canonical lift of the cone `(q ≫ t, r, κ)` into `A`. Let `hV ×_X hU` be
the 2-fibre product of `vi` and `w ≫ π'`, with first projection `p₁ : hV ×_X hU ⟶ hV`, second
projection `p₂ : hV ×_X hU ⟶ hU`, and the invertible modification `(p₂ ≫ w) ≫ π' ≅ p₁ ≫ vi`
supplied by this 2-fibre product. Then there are a strong transformation `σ : hV ×_X hU ⟶ A` (it
may be taken to be the canonical lift into `A` of the cone `(p₂ ≫ w, p₁, that modification)`) and
a strong transformation `e` from the 2-fibre product of `σ` and `a` over `A` to the 2-fibre product
of `w` and `q ≫ t` over `E'` whose component at every test `b` of `Cᵒᵖ` is an equivalence of
categories. The objects of the fibre over `b` of the 2-fibre product of `w` and `q ≫ t` over `E'`
are the triples `(x, y, α)` with `x` an object of `hU(b)`, `y` an object of `hW(b)` and
`α : w(x) ≅ t(q(y))` an isomorphism in `E'(b)`. As the components of a strong transformation,
these equivalences are compatible with restriction: they commute with the restriction functors
along every morphism of tests. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.chart_pasting_equiv"]
theorem chart_pasting_equiv
    {C : Type u₁} [Category.{v₁} C]
    {X E' HU HV HW HT : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
    (π' : E' ⟶ X) (vi : HV ⟶ X)
    (w : HU ⟶ E') (t : HT ⟶ E') (q : HW ⟶ HT) (r : HW ⟶ HV)
    (κ : (q ≫ t) ≫ π' ≅ r ≫ vi) :
    ∃ (σ : TauCeti.Stack.twoFiberProduct.{w, v} vi (w ≫ π') ⟶
        TauCeti.Stack.twoFiberProduct.{w, v} π' vi)
      (e : TauCeti.Stack.twoFiberProduct.{w, v} σ
          (twoFibreProductLift π' vi (q ≫ t) r κ) ⟶
        TauCeti.Stack.twoFiberProduct.{w, v} w (q ≫ t)),
      ∀ b : Cᵒᵖ, (e.app ⟨b⟩).toFunctor.IsEquivalence := by
  -- `p₁`, `p₂` are the projections of `B = HV ×_X HU`.
  let p₁ := TauCeti.Stack.twoFiberProduct.fst.{w, v} vi (w ≫ π')
  let p₂ := TauCeti.Stack.twoFiberProduct.snd.{w, v} vi (w ≫ π')
  -- The cone modification for `σ`: `(p₂ ≫ w) ≫ π' ≅ p₁ ≫ vi`.
  let σmod : (p₂ ≫ w) ≫ π' ≅ p₁ ≫ vi :=
    (α_ _ _ _) ≪≫ (TauCeti.Stack.twoFiberProduct.iso.{w, v} vi (w ≫ π')).symm
  -- `σ : B ⟶ A` is the canonical lift of `(p₂ ≫ w, p₁, σmod)`.
  let σ : TauCeti.Stack.twoFiberProduct.{w, v} vi (w ≫ π') ⟶
      TauCeti.Stack.twoFiberProduct.{w, v} π' vi :=
    twoFibreProductLift π' vi (p₂ ≫ w) p₁ σmod
  -- The two projections of `D₁ = B ×_A HW`.
  let f₁ := TauCeti.Stack.twoFiberProduct.fst.{w, v} σ (twoFibreProductLift π' vi (q ≫ t) r κ)
  let f₂ := TauCeti.Stack.twoFiberProduct.snd.{w, v} σ (twoFibreProductLift π' vi (q ≫ t) r κ)
  let s₁ := TauCeti.Stack.twoFiberProduct.fst.{w, v} π' vi
  -- The cone modification for `e`: `(f₁ ≫ p₂) ≫ w ≅ f₂ ≫ (q ≫ t)`, pasted from
  -- `σ ≫ s₁ ≅ p₂ ≫ w`, the structure iso of `D₁`, and `a ≫ s₁ ≅ q ≫ t`.
  let emod : (f₁ ≫ p₂) ≫ w ≅ f₂ ≫ (q ≫ t) :=
    (α_ _ _ _) ≪≫ whiskerLeftIso f₁ (twoFibreProductLift_fstIso π' vi (p₂ ≫ w) p₁ σmod).symm ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{w, v} σ
        (twoFibreProductLift π' vi (q ≫ t) r κ)) s₁ ≪≫
      (α_ _ _ _) ≪≫
      whiskerLeftIso f₂ (twoFibreProductLift_fstIso π' vi (q ≫ t) r κ)
  refine ⟨σ, twoFibreProductLift w (q ≫ t) (f₁ ≫ p₂) f₂ emod, ?_⟩
  intro b
  -- The components of `κ` at `b`, as isomorphisms.
  let κiso : ∀ y : HW.obj ⟨b⟩,
      (π'.app ⟨b⟩).toFunctor.obj (((q ≫ t).app ⟨b⟩).toFunctor.obj y) ≅
        (vi.app ⟨b⟩).toFunctor.obj ((r.app ⟨b⟩).toFunctor.obj y) := fun y ↦
    ⟨(κ.hom.as.app ⟨b⟩).toNatTrans.app y, (κ.inv.as.app ⟨b⟩).toNatTrans.app y,
     congrArg (fun m ↦ (m.as.app ⟨b⟩).toNatTrans.app y) κ.hom_inv_id,
     congrArg (fun m ↦ (m.as.app ⟨b⟩).toNatTrans.app y) κ.inv_hom_id⟩
  -- The inverse component of `twoFibreProductLift_fstIso` is the identity.
  have hfstInv : ∀ {C' : Type u₁} [Category.{v₁} C']
      {F' G' H' K' : LocallyDiscrete C'ᵒᵖ ⥤ᵖ Cat.{v, max v w}}
      (f : F' ⟶ G') (g : H' ⟶ G') (A : K' ⟶ F') (B : K' ⟶ H') (θ : A ≫ f ≅ B ≫ g)
      (b : LocallyDiscrete C'ᵒᵖ) (k : K'.obj b),
      ((twoFibreProductLift_fstIso f g A B θ).inv.as.app b).toNatTrans.app k = 𝟙 _ := by
    intro C' _ F' G' H' K' f g A B θ b k
    have hcomp := congrArg (fun m => (m.as.app b).toNatTrans.app k)
      (twoFibreProductLift_fstIso f g A B θ).hom_inv_id
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
      twoFibreProductLift_fstIso_hom_app, Category.id_comp] at hcomp
    exact (Category.id_comp _).symm.trans hcomp
  -- Components of `e` at `b` on objects and morphisms.
  have hEfst : ∀ k : (TauCeti.Stack.twoFiberProduct.{w, v} σ
        (twoFibreProductLift π' vi (q ≫ t) r κ)).obj ⟨b⟩,
      (((twoFibreProductLift w (q ≫ t) (f₁ ≫ p₂) f₂ emod).app ⟨b⟩).toFunctor.obj k).fst =
        k.fst.snd := by
    intro _
    rfl
  have hEsnd : ∀ k : (TauCeti.Stack.twoFiberProduct.{w, v} σ
        (twoFibreProductLift π' vi (q ≫ t) r κ)).obj ⟨b⟩,
      (((twoFibreProductLift w (q ≫ t) (f₁ ≫ p₂) f₂ emod).app ⟨b⟩).toFunctor.obj k).snd =
        k.snd := by
    intro _
    rfl
  have hEiso : ∀ k : (TauCeti.Stack.twoFiberProduct.{w, v} σ
        (twoFibreProductLift π' vi (q ≫ t) r κ)).obj ⟨b⟩,
      (((twoFibreProductLift w (q ≫ t) (f₁ ≫ p₂) f₂ emod).app ⟨b⟩).toFunctor.obj k).iso.hom =
        (k.iso.hom).fst := by
    intro k
    change (emod.hom.as.app ⟨b⟩).toNatTrans.app k = (k.iso.hom).fst
    simp only [emod, Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app]
    simp [s₁, σ]
    have hf1 : (f₁.app ⟨b⟩ ◁
          (twoFibreProductLift_fstIso π' vi (p₂ ≫ w) p₁ σmod).inv.as.app ⟨b⟩).toNatTrans.app k =
        𝟙 _ :=
      hfstInv π' vi (p₂ ≫ w) p₁ σmod ⟨b⟩ ((f₁.app ⟨b⟩).toFunctor.obj k)
    have hf2 : ((TauCeti.Stack.twoFiberProduct.iso σ
          (twoFibreProductLift π' vi (q ≫ t) r κ)).hom.as.app ⟨b⟩ ▷
        s₁.app ⟨b⟩).toNatTrans.app k = (k.iso.hom).fst :=
      rfl
    have hf3 : (f₂.app ⟨b⟩ ◁
          (twoFibreProductLift_fstIso π' vi (q ≫ t) r κ).hom.as.app ⟨b⟩).toNatTrans.app k =
        𝟙 _ :=
      twoFibreProductLift_fstIso_hom_app π' vi (q ≫ t) r κ ⟨b⟩ ((f₂.app ⟨b⟩).toFunctor.obj k)
    exact (congrArg (· ≫ (((TauCeti.Stack.twoFiberProduct.iso σ
          (twoFibreProductLift π' vi (q ≫ t) r κ)).hom.as.app ⟨b⟩ ▷
        s₁.app ⟨b⟩).toNatTrans.app k ≫
      (f₂.app ⟨b⟩ ◁ (twoFibreProductLift_fstIso π' vi (q ≫ t) r κ).hom.as.app ⟨b⟩).toNatTrans.app k))
      hf1).trans ((Category.id_comp _).trans ((congrArg (· ≫
        (f₂.app ⟨b⟩ ◁ (twoFibreProductLift_fstIso π' vi (q ≫ t) r κ).hom.as.app ⟨b⟩).toNatTrans.app k)
        hf2).trans ((congrArg ((k.iso.hom).fst ≫ ·) hf3).trans (Category.comp_id _))))
  have hEmapfst : ∀ {k k' : (TauCeti.Stack.twoFiberProduct.{w, v} σ
        (twoFibreProductLift π' vi (q ≫ t) r κ)).obj ⟨b⟩} (φ : k ⟶ k'),
      (((twoFibreProductLift w (q ≫ t) (f₁ ≫ p₂) f₂ emod).app ⟨b⟩).toFunctor.map φ).fst =
        φ.fst.snd := by
    intro _ _ _
    rfl
  have hEmapsnd : ∀ {k k' : (TauCeti.Stack.twoFiberProduct.{w, v} σ
        (twoFibreProductLift π' vi (q ≫ t) r κ)).obj ⟨b⟩} (φ : k ⟶ k'),
      (((twoFibreProductLift w (q ≫ t) (f₁ ≫ p₂) f₂ emod).app ⟨b⟩).toFunctor.map φ).snd =
        φ.snd := by
    intro _ _ _
    rfl
  -- Components of `σ` at `b`.
  have hSiso : ∀ u : (TauCeti.Stack.twoFiberProduct.{w, v} vi (w ≫ π')).obj ⟨b⟩,
      ((σ.app ⟨b⟩).toFunctor.obj u).iso.hom = u.iso.inv := by
    intro u
    change (σmod.hom.as.app ⟨b⟩).toNatTrans.app u = u.iso.inv
    change 𝟙 _ ≫ u.iso.inv = u.iso.inv
    simp
  have hSmapfst : ∀ {u u' : (TauCeti.Stack.twoFiberProduct.{w, v} vi (w ≫ π')).obj ⟨b⟩}
      (φ : u ⟶ u'), ((σ.app ⟨b⟩).toFunctor.map φ).fst =
        (w.app ⟨b⟩).toFunctor.map φ.snd := by
    intro _ _ _
    rfl
  have hSmapsnd : ∀ {u u' : (TauCeti.Stack.twoFiberProduct.{w, v} vi (w ≫ π')).obj ⟨b⟩}
      (φ : u ⟶ u'), ((σ.app ⟨b⟩).toFunctor.map φ).snd = φ.fst := by
    intro _ _ _
    rfl
  -- Components of `a = twoFibreProductLift π' vi (q ≫ t) r κ` at `b`.
  have hAiso : ∀ y : HW.obj ⟨b⟩,
      (((twoFibreProductLift π' vi (q ≫ t) r κ).app ⟨b⟩).toFunctor.obj y).iso.hom =
        (κiso y).hom := by
    intro y
    rfl
  have hAmapfst : ∀ {y y' : HW.obj ⟨b⟩} (ψ : y ⟶ y'),
      (((twoFibreProductLift π' vi (q ≫ t) r κ).app ⟨b⟩).toFunctor.map ψ).fst =
        ((q ≫ t).app ⟨b⟩).toFunctor.map ψ := by
    intro _ _ _
    rfl
  have hAmapsnd : ∀ {y y' : HW.obj ⟨b⟩} (ψ : y ⟶ y'),
      (((twoFibreProductLift π' vi (q ≫ t) r κ).app ⟨b⟩).toFunctor.map ψ).snd =
        (r.app ⟨b⟩).toFunctor.map ψ := by
    intro _ _ _
    rfl
  -- Naturality of `κiso`.
  have hκnat : ∀ {y y' : HW.obj ⟨b⟩} (ψ : y ⟶ y'),
      (π'.app ⟨b⟩).toFunctor.map (((q ≫ t).app ⟨b⟩).toFunctor.map ψ) ≫ (κiso y').hom =
        (κiso y).hom ≫ (vi.app ⟨b⟩).toFunctor.map ((r.app ⟨b⟩).toFunctor.map ψ) := by
    intro _ _ ψ
    exact (κ.hom.as.app ⟨b⟩).toNatTrans.naturality ψ
  refine ⟨?_, ?_, ?_⟩
  · -- Faithful: the `HV` component of a morphism is forced by its compatibility.
    refine ⟨?_⟩
    intro X Y φ ψ h
    have h1 : φ.fst.snd = ψ.fst.snd := by
      have hh := congrArg Limits.CategoricalPullback.Hom.fst h
      rwa [hEmapfst, hEmapfst] at hh
    have h2 : φ.snd = ψ.snd := by
      have hh := congrArg Limits.CategoricalPullback.Hom.snd h
      rwa [hEmapsnd, hEmapsnd] at hh
    have hφ : φ.fst.fst ≫ (Y.iso.hom).snd =
        (X.iso.hom).snd ≫ (r.app ⟨b⟩).toFunctor.map φ.snd := by
      have hw := congrArg Limits.CategoricalPullback.Hom.snd φ.w
      simp only [TauCeti.Stack.twoFiberProduct.comp_snd', hSmapsnd, hAmapsnd] at hw
      exact hw
    have hψ : ψ.fst.fst ≫ (Y.iso.hom).snd =
        (X.iso.hom).snd ≫ (r.app ⟨b⟩).toFunctor.map ψ.snd := by
      have hw := congrArg Limits.CategoricalPullback.Hom.snd ψ.w
      simp only [TauCeti.Stack.twoFiberProduct.comp_snd', hSmapsnd, hAmapsnd] at hw
      exact hw
    have h3 : φ.fst.fst = ψ.fst.fst := by
      have e1 : φ.fst.fst =
          ((X.iso.hom).snd ≫ (r.app ⟨b⟩).toFunctor.map φ.snd) ≫ (Y.iso.inv).snd :=
        (Iso.eq_comp_inv ((Limits.CategoricalPullback.π₂ (π'.app ⟨b⟩).toFunctor
          (vi.app ⟨b⟩).toFunctor).mapIso Y.iso)).2 hφ
      have e2 : ψ.fst.fst =
          ((X.iso.hom).snd ≫ (r.app ⟨b⟩).toFunctor.map ψ.snd) ≫ (Y.iso.inv).snd :=
        (Iso.eq_comp_inv ((Limits.CategoricalPullback.π₂ (π'.app ⟨b⟩).toFunctor
          (vi.app ⟨b⟩).toFunctor).mapIso Y.iso)).2 hψ
      rw [e1, e2, h2]
    apply Limits.CategoricalPullback.hom_ext
    · apply Limits.CategoricalPullback.hom_ext
      · exact h3
      · exact h1
    · exact h2
  · -- Full: the preimage morphism, with `HV` component forced by compatibility.
    refine ⟨?_⟩
    intro X Y ψ
    have hψfst : (w.app ⟨b⟩).toFunctor.map ψ.fst ≫ (Y.iso.hom).fst =
        (X.iso.hom).fst ≫ ((q ≫ t).app ⟨b⟩).toFunctor.map ψ.snd := by
      have hw := ψ.w
      rwa [hEiso, hEiso] at hw
    have hXw : (π'.app ⟨b⟩).toFunctor.map (X.iso.hom).fst ≫ (κiso X.snd).hom =
        (X.fst).iso.inv ≫ (vi.app ⟨b⟩).toFunctor.map (X.iso.hom).snd := by
      have hw := X.iso.hom.w
      rwa [hSiso, hAiso] at hw
    have hYw : (π'.app ⟨b⟩).toFunctor.map (Y.iso.hom).fst ≫ (κiso Y.snd).hom =
        (Y.fst).iso.inv ≫ (vi.app ⟨b⟩).toFunctor.map (Y.iso.hom).snd := by
      have hw := Y.iso.hom.w
      rwa [hSiso, hAiso] at hw
    have hX2 : (X.fst).iso.hom ≫ (π'.app ⟨b⟩).toFunctor.map (X.iso.hom).fst ≫
        (κiso X.snd).hom = (vi.app ⟨b⟩).toFunctor.map (X.iso.hom).snd :=
      (congrArg _ hXw).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (vi.app ⟨b⟩).toFunctor.map (X.iso.hom).snd) (X.fst).iso.hom_inv_id).trans (Category.id_comp _)))
    have hY2 : (Y.fst).iso.hom ≫ (π'.app ⟨b⟩).toFunctor.map (Y.iso.hom).fst ≫
        (κiso Y.snd).hom = (vi.app ⟨b⟩).toFunctor.map (Y.iso.hom).snd :=
      (congrArg _ hYw).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (vi.app ⟨b⟩).toFunctor.map (Y.iso.hom).snd) (Y.fst).iso.hom_inv_id).trans (Category.id_comp _)))
    have hψπ : (π'.app ⟨b⟩).toFunctor.map ((w.app ⟨b⟩).toFunctor.map ψ.fst) ≫
        (π'.app ⟨b⟩).toFunctor.map (Y.iso.hom).fst =
        (π'.app ⟨b⟩).toFunctor.map (X.iso.hom).fst ≫
          (π'.app ⟨b⟩).toFunctor.map (((q ≫ t).app ⟨b⟩).toFunctor.map ψ.snd) :=
      (((π'.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans (congrArg _ hψfst)).trans
        ((π'.app ⟨b⟩).toFunctor.map_comp _ _)
    refine ⟨⟨⟨(X.iso.hom).snd ≫ (r.app ⟨b⟩).toFunctor.map ψ.snd ≫ (Y.iso.inv).snd,
      ψ.fst, ?_⟩, ψ.snd, ?_⟩, ?_⟩
    · -- Compatibility in `B`, by cancelling `π'θ_Y ≫ κ_Y` on the right.
      haveI : Mono ((π'.app ⟨b⟩).toFunctor.mapIso
          ((Limits.CategoricalPullback.π₁ (π'.app ⟨b⟩).toFunctor
            (vi.app ⟨b⟩).toFunctor).mapIso Y.iso)).hom :=
        inferInstanceAs (Mono ((π'.app ⟨b⟩).toFunctor.mapIso
          ((Limits.CategoricalPullback.π₁ (π'.app ⟨b⟩).toFunctor
            (vi.app ⟨b⟩).toFunctor).mapIso Y.iso)).hom)
      haveI : Mono ((π'.app ⟨b⟩).toFunctor.map (Y.iso.hom).fst) :=
        inferInstanceAs (Mono ((π'.app ⟨b⟩).toFunctor.mapIso
          ((Limits.CategoricalPullback.π₁ (π'.app ⟨b⟩).toFunctor
            (vi.app ⟨b⟩).toFunctor).mapIso Y.iso)).hom)
      haveI : IsIso ((π'.app ⟨b⟩).toFunctor.map (Y.iso.hom).fst ≫ (κiso Y.snd).hom) :=
        inferInstanceAs (IsIso (((π'.app ⟨b⟩).toFunctor.mapIso
          ((Limits.CategoricalPullback.π₁ (π'.app ⟨b⟩).toFunctor
            (vi.app ⟨b⟩).toFunctor).mapIso Y.iso)) ≪≫ (κiso Y.snd)).hom)
      haveI : Mono ((π'.app ⟨b⟩).toFunctor.map (Y.iso.hom).fst ≫ (κiso Y.snd).hom) :=
        inferInstance
      have hψπ' : (π'.app ⟨b⟩).toFunctor.map ((w.app ⟨b⟩).toFunctor.map ψ.fst) ≫
            (π'.app ⟨b⟩).toFunctor.map (Y.iso.hom).fst ≫ (κiso Y.snd).hom =
          (π'.app ⟨b⟩).toFunctor.map (X.iso.hom).fst ≫
            (π'.app ⟨b⟩).toFunctor.map (((q ≫ t).app ⟨b⟩).toFunctor.map ψ.snd) ≫
              (κiso Y.snd).hom :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (κiso Y.snd).hom) hψπ).trans (Category.assoc _ _ _))
      have hθs : (vi.app ⟨b⟩).toFunctor.map (Y.iso.inv).snd ≫
          (vi.app ⟨b⟩).toFunctor.map (Y.iso.hom).snd = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, ← TauCeti.Stack.twoFiberProduct.comp_snd',
          Iso.inv_hom_id, TauCeti.Stack.twoFiberProduct.id_snd', CategoryTheory.Functor.map_id]
      have hHV : (vi.app ⟨b⟩).toFunctor.map
            ((X.iso.hom).snd ≫ (r.app ⟨b⟩).toFunctor.map ψ.snd ≫ (Y.iso.inv).snd) =
          (vi.app ⟨b⟩).toFunctor.map (X.iso.hom).snd ≫
            (vi.app ⟨b⟩).toFunctor.map ((r.app ⟨b⟩).toFunctor.map ψ.snd) ≫
              (vi.app ⟨b⟩).toFunctor.map (Y.iso.inv).snd :=
        ((vi.app ⟨b⟩).toFunctor.map_comp _ _).trans
          (congrArg _ ((vi.app ⟨b⟩).toFunctor.map_comp _ _))
      have stepL : (((vi.app ⟨b⟩).toFunctor.map
              ((X.iso.hom).snd ≫ (r.app ⟨b⟩).toFunctor.map ψ.snd ≫ (Y.iso.inv).snd) ≫
            (Y.fst).iso.hom) ≫
          ((π'.app ⟨b⟩).toFunctor.map (Y.iso.hom).fst ≫ (κiso Y.snd).hom)) =
          (vi.app ⟨b⟩).toFunctor.map (X.iso.hom).snd ≫
            (vi.app ⟨b⟩).toFunctor.map ((r.app ⟨b⟩).toFunctor.map ψ.snd) :=
        (Category.assoc _ _ _).trans
          ((congrArg ((vi.app ⟨b⟩).toFunctor.map
              ((X.iso.hom).snd ≫ (r.app ⟨b⟩).toFunctor.map ψ.snd ≫ (Y.iso.inv).snd) ≫ ·)
            hY2).trans
            ((congrArg (· ≫ (vi.app ⟨b⟩).toFunctor.map (Y.iso.hom).snd) hHV).trans
              ((Category.assoc _ _ _).trans
                ((congrArg ((vi.app ⟨b⟩).toFunctor.map (X.iso.hom).snd ≫ ·)
                  (Category.assoc _ _ _)).trans
                  ((congrArg ((vi.app ⟨b⟩).toFunctor.map (X.iso.hom).snd ≫
                      (vi.app ⟨b⟩).toFunctor.map ((r.app ⟨b⟩).toFunctor.map ψ.snd) ≫ ·)
                    hθs).trans
                    (congrArg ((vi.app ⟨b⟩).toFunctor.map (X.iso.hom).snd ≫ ·)
                      (Category.comp_id _)))))))
      have stepR : (((X.fst).iso.hom ≫
              (π'.app ⟨b⟩).toFunctor.map ((w.app ⟨b⟩).toFunctor.map ψ.fst)) ≫
            ((π'.app ⟨b⟩).toFunctor.map (Y.iso.hom).fst ≫ (κiso Y.snd).hom)) =
          (vi.app ⟨b⟩).toFunctor.map (X.iso.hom).snd ≫
            (vi.app ⟨b⟩).toFunctor.map ((r.app ⟨b⟩).toFunctor.map ψ.snd) :=
        (Category.assoc _ _ _).trans
          ((congrArg ((X.fst).iso.hom ≫ ·) hψπ').trans
            ((congrArg ((X.fst).iso.hom ≫
                (π'.app ⟨b⟩).toFunctor.map (X.iso.hom).fst ≫ ·) (hκnat ψ.snd)).trans
              ((Category.assoc _ _ _).symm.trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ (vi.app ⟨b⟩).toFunctor.map
                      ((r.app ⟨b⟩).toFunctor.map ψ.snd)) (Category.assoc _ _ _)).trans
                    (congrArg (· ≫ (vi.app ⟨b⟩).toFunctor.map
                      ((r.app ⟨b⟩).toFunctor.map ψ.snd)) hX2))))))
      apply (cancel_mono ((π'.app ⟨b⟩).toFunctor.map (Y.iso.hom).fst ≫ (κiso Y.snd).hom)).mp
      exact stepL.trans stepR.symm
    · -- Compatibility in `D₁`.
      apply Limits.CategoricalPullback.hom_ext
      · simp only [TauCeti.Stack.twoFiberProduct.comp_fst', hSmapfst, hAmapfst]
        exact hψfst
      · simp only [TauCeti.Stack.twoFiberProduct.comp_snd', hSmapsnd, hAmapsnd]
        have hθs0 : (Y.iso.inv).snd ≫ (Y.iso.hom).snd = 𝟙 _ := by
          rw [← TauCeti.Stack.twoFiberProduct.comp_snd', Iso.inv_hom_id,
            TauCeti.Stack.twoFiberProduct.id_snd']
        exact (congrArg (· ≫ (Y.iso.hom).snd) (Category.assoc _ _ _).symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (((X.iso.hom).snd ≫ (r.app ⟨b⟩).toFunctor.map ψ.snd) ≫ ·)
              hθs0).trans (Category.comp_id _)))
    · -- The image under `e` is `ψ`.
      apply Limits.CategoricalPullback.hom_ext
      · exact hEmapfst _
      · exact hEmapsnd _
  · -- Essentially surjective: the preimage object with `HV` component `r(z.snd)`.
    refine ⟨?_⟩
    intro z
    have step2 : (π'.app ⟨b⟩).toFunctor.map z.iso.hom ≫ (κiso z.snd).hom =
        (((κiso z.snd).symm ≪≫
            ((π'.app ⟨b⟩).toFunctor.mapIso z.iso).symm).inv) ≫
          (vi.app ⟨b⟩).toFunctor.map (𝟙 _) := by simp; rfl
    have hS := hSiso ⟨(r.app ⟨b⟩).toFunctor.obj z.snd, z.fst, (κiso z.snd).symm ≪≫ ((π'.app ⟨b⟩).toFunctor.mapIso z.iso).symm⟩
    have step3 : (((κiso z.snd).symm ≪≫ ((π'.app ⟨b⟩).toFunctor.mapIso z.iso).symm).inv) ≫ (vi.app ⟨b⟩).toFunctor.map (𝟙 ((r.app ⟨b⟩).toFunctor.obj z.snd)) = ((σ.app ⟨b⟩).toFunctor.obj ⟨(r.app ⟨b⟩).toFunctor.obj z.snd, z.fst, (κiso z.snd).symm ≪≫ ((π'.app ⟨b⟩).toFunctor.mapIso z.iso).symm⟩).iso.hom ≫ (vi.app ⟨b⟩).toFunctor.map (Iso.refl _).hom :=
      congrArg (· ≫ (vi.app ⟨b⟩).toFunctor.map (Iso.refl _).hom) hS.symm
    have hθproof : (π'.app ⟨b⟩).toFunctor.map z.iso.hom ≫
          (((twoFibreProductLift π' vi (q ≫ t) r κ).app ⟨b⟩).toFunctor.obj z.snd).iso.hom =
        ((σ.app ⟨b⟩).toFunctor.obj ⟨(r.app ⟨b⟩).toFunctor.obj z.snd, z.fst, (κiso z.snd).symm ≪≫ ((π'.app ⟨b⟩).toFunctor.mapIso z.iso).symm⟩).iso.hom ≫
          (vi.app ⟨b⟩).toFunctor.map (Iso.refl _).hom :=
      (congrArg _ (hAiso z.snd)).trans (step2.trans step3)
    refine ⟨⟨⟨(r.app ⟨b⟩).toFunctor.obj z.snd, z.fst,
        (κiso z.snd).symm ≪≫ ((π'.app ⟨b⟩).toFunctor.mapIso z.iso).symm⟩, z.snd,
      Limits.CategoricalPullback.mkIso z.iso (Iso.refl _) hθproof⟩, ⟨?_⟩⟩
    exact Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      have hz1 : (w.app ⟨b⟩).toFunctor.map (Iso.refl _).hom ≫ z.iso.hom = z.iso.hom := by
        simp
      have hz3 : (((twoFibreProductLift w (q ≫ t) (f₁ ≫ p₂) f₂ emod).app ⟨b⟩).toFunctor.obj
            ⟨⟨(r.app ⟨b⟩).toFunctor.obj z.snd, z.fst, (κiso z.snd).symm ≪≫ ((π'.app ⟨b⟩).toFunctor.mapIso z.iso).symm⟩, z.snd,
              Limits.CategoricalPullback.mkIso z.iso (Iso.refl _) hθproof⟩).iso.hom =
          (((twoFibreProductLift w (q ≫ t) (f₁ ≫ p₂) f₂ emod).app ⟨b⟩).toFunctor.obj
            ⟨⟨(r.app ⟨b⟩).toFunctor.obj z.snd, z.fst, (κiso z.snd).symm ≪≫ ((π'.app ⟨b⟩).toFunctor.mapIso z.iso).symm⟩, z.snd,
              Limits.CategoricalPullback.mkIso z.iso (Iso.refl _) hθproof⟩).iso.hom ≫
            ((q ≫ t).app ⟨b⟩).toFunctor.map (Iso.refl _).hom := by
        simp
      have hz2 : z.iso.hom =
          (((twoFibreProductLift w (q ≫ t) (f₁ ≫ p₂) f₂ emod).app ⟨b⟩).toFunctor.obj
            ⟨⟨(r.app ⟨b⟩).toFunctor.obj z.snd, z.fst, (κiso z.snd).symm ≪≫ ((π'.app ⟨b⟩).toFunctor.mapIso z.iso).symm⟩, z.snd,
              Limits.CategoricalPullback.mkIso z.iso (Iso.refl _) hθproof⟩).iso.hom ≫
            ((q ≫ t).app ⟨b⟩).toFunctor.map (Iso.refl _).hom :=
        (Eq.refl _).trans ((hEiso _).symm.trans hz3)
      exact hz1.trans hz2)
end HodgeAtoms.Stack
