module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representable open immersion pulls back to a scheme open immersion, and the represented
pullback is fibrewise equivalent to the 2-fibre product. -/
@[blueprint "pullback_open_representation"]
theorem representableOpenImmersion_pullback_representation
    {S : Scheme.{u}} {V Y : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom (schemeStack S) Y)
    (j : StackInGroupoids.Hom V Y)
    (hj : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor j) :
    ∃ (U : Scheme.{u}) (ι : U ⟶ S)
      (φ : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack j t)),
      IsOpenImmersion ι ∧ φ.IsFiberwiseEquiv ∧
      Nonempty
        ((show (schemeStack U).toSchPseudofunctor ⟶
            (schemeStack S).toSchPseudofunctor from
            φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)) ≅
          (show (schemeStack U).toSchPseudofunctor ⟶
            (schemeStack S).toSchPseudofunctor from
            HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι))) ∧
      Nonempty
        ((show (schemeStack U).toSchPseudofunctor ⟶
            Y.toSchPseudofunctor from
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp t) ≅
          (show (schemeStack U).toSchPseudofunctor ⟶
            Y.toSchPseudofunctor from
            (φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j t)).vcomp j)) := by
  classical
  obtain ⟨R, W, e, hιopen⟩ := hj.2.2 S t
  have hmap : e.inv ≫ R.toBase = yoneda.map (yoneda.preimage (e.inv ≫ R.toBase)) :=
    (yoneda.map_preimage _).symm
  set ι : W ⟶ S := yoneda.preimage (e.inv ≫ R.toBase) with hιdef
  -- the fibres of the 2-fibre product stack are thin: `R.equiv` is an equivalence onto them
  -- from a discrete category
  have subDisc : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩} (p q : x ⟶ y), p = q := by
    intro F b x y p q
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    rfl
  have hthin : ∀ (b : Scheme.{u}ᵒᵖ)
      {c₁ c₂ : Limits.CategoricalPullback (j.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
      (k₁ k₂ : c₁ ⟶ c₂), k₁ = k₂ := by
    intro b c₁ c₂ k₁ k₂
    have := R.isEquivalence b
    exact (R.equiv b).asEquivalence.inverse.map_injective (subDisc _ _)
  have eMapEquiv : ∀ b : Scheme.{u}ᵒᵖ,
      (((HodgeAtoms.Stack.ofPresheafHom (e.inv : yoneda.obj W ⟶ R.space)).app ⟨b⟩).toFunctor).IsEquivalence := by
    intro b
    have hIH : ∀ f : (yoneda.obj W).obj b, e.hom.app b (e.inv.app b f) = f := fun f =>
      congrArg (fun η : yoneda.obj W ⟶ yoneda.obj W => η.app b f) e.inv_hom_id
    have hHI : ∀ y : R.space.obj b, e.inv.app b (e.hom.app b y) = y := fun y =>
      congrArg (fun η : R.space ⟶ R.space => η.app b y) e.hom_inv_id
    refine Functor.IsEquivalence.mk'
      (((HodgeAtoms.Stack.ofPresheafHom (e.hom : R.space ⟶ yoneda.obj W)).app ⟨b⟩).toFunctor) ?_ ?_
    · exact NatIso.ofComponents
        (fun x => Pseudofunctor.ofPresheaf.isoMk (X := b) (hIH x.down.as).symm)
        (fun {x y} f => Subsingleton.elim _ _)
    · exact NatIso.ofComponents
        (fun y => Pseudofunctor.ofPresheaf.isoMk (X := b) (hHI y.down.as))
        (fun {x y} f => Subsingleton.elim _ _)
  let eMap := HodgeAtoms.Stack.ofPresheafHom (e.inv : yoneda.obj W ⟶ R.space)
  let φ : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack j t) :=
    { app b := ((eMap.app b).toFunctor ⋙ R.equiv b.as).toCatHom
      naturality {a b} u := Cat.Hom.isoMk
        ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (Cat.Hom.toNatIso (eMap.naturality u))
            (R.equiv b.as) ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (eMap.app a).toFunctor (R.naturality u.as))
      naturality_naturality {a b u v} η := by
        obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        ext x
        exact hthin b.as _ _
      naturality_id a := by
        ext x
        exact hthin a.as _ _
      naturality_comp {a b c} u v := by
        ext x
        exact hthin c.as _ _ }
  refine ⟨W, yoneda.preimage (e.inv ≫ R.toBase), φ, hιopen, ?_, ?_⟩
  · refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff φ).mpr fun T => ?_
    have hE2 := R.isEquivalence (op T)
    have hE1 := eMapEquiv (op T)
    exact inferInstanceAs (((eMap.app ⟨op T⟩).toFunctor ⋙ R.equiv (op T)).IsEquivalence)
  · -- the 2-isomorphism
    -- the final 2-isomorphism, proved for an abstract `Φ` to keep `φ` opaque in unification
    have main : ∀ (Φ : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack j t)),
        (∀ (b : LocallyDiscrete (Scheme.{u}ᵒᵖ)), (Φ.app b).toFunctor =
          ((eMap.app b).toFunctor ⋙ R.equiv b.as)) →
        Nonempty
            ((show (schemeStack W).toSchPseudofunctor ⟶
                (schemeStack S).toSchPseudofunctor from
                Φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)) ≅
              (show (schemeStack W).toSchPseudofunctor ⟶
                (schemeStack S).toSchPseudofunctor from
                ofPresheafHom (yoneda.map ι))) ∧
        Nonempty
          ((show (schemeStack W).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from
          (ofPresheafHom (yoneda.map ι)).vcomp t) ≅
        (show (schemeStack W).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from
          (Φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j t)).vcomp j)) := by
      intro Φ hΦapp
      have key : ∀ (b : Scheme.{u}ᵒᵖ) (x : (Pseudofunctor.ofPresheaf (yoneda.obj W)).obj ⟨b⟩),
          ((Φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)).app ⟨b⟩).toFunctor.obj x =
            ((ofPresheafHom (yoneda.map ι)).app ⟨b⟩).toFunctor.obj x := by
        intro b x
        show ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t).app ⟨b⟩).toFunctor.obj
          ((Φ.app ⟨b⟩).toFunctor.obj x) = _
        rw [hΦapp ⟨b⟩]
        show ((R.equiv b).obj ((eMap.app ⟨b⟩).toFunctor.obj x)).snd = _
        refine ULift.ext (Discrete.ext ?_)
        have h1 : pt (yoneda.obj S)
            ((R.equiv b).obj ((eMap.app ⟨b⟩).toFunctor.obj x)).snd =
            R.toBase.app b (e.inv.app b x.down.as) := rfl
        have h2 : R.toBase.app b (e.inv.app b x.down.as) =
            (yoneda.map ι).app b x.down.as := by
          have h2 := congrArg (fun η : yoneda.obj W ⟶ yoneda.obj S => η.app b x.down.as) hmap
          simpa using h2
        exact h1.trans h2
      -- the thin modification `Φ ≫ snd ≅ h_ι`
      have ν : (show (schemeStack W).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor from
          Φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)) ≅
        (show (schemeStack W).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor from
          ofPresheafHom (yoneda.map ι)) :=
        Pseudofunctor.StrongTrans.isoMk (fun b => Cat.Hom.isoMk (NatIso.ofComponents
          (fun x => eqToIso (key b.as x))
          (fun {x y} k => subDisc _ _)))
          (fun {a b} u => by ext x; exact subDisc _ _)
      exact ⟨⟨ν⟩, ⟨(Bicategory.whiskerRightIso ν t).symm ≪≫
        Pseudofunctor.StrongTrans.associator Φ
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t) t ≪≫
        (Bicategory.whiskerLeftIso Φ
          (TauCeti.Stack.twoFiberProduct.iso j t)).symm ≪≫
        (Pseudofunctor.StrongTrans.associator Φ
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j t) j).symm⟩⟩
    exact main φ (fun b => rfl)

end HodgeAtoms.Stack
