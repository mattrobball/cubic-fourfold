module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Any two algebraic-space representations `R`, `R'` of the same 2-fibre product `F ×_G h_T`
have isomorphic representing spaces, by an isomorphism `e` over `h_T`:
`e ≫ R'.toBase = R.toBase`. -/
@[blueprint "def.stack_layer.users.prestable_curves.space_representation_iso_over_base"]
theorem space_representation_iso_over_base
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R R' : SpaceRep f t) :
    ∃ e : R.space ≅ R'.space, e.hom ≫ R'.toBase = R.toBase := by
  classical
  let pointEquiv : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ ≌
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨b⟩ := by
    intro b
    letI : (R.equiv b).IsEquivalence := R.isEquivalence b
    letI : (R'.equiv b).IsEquivalence := R'.isEquivalence b
    exact (R.equiv b).asEquivalence.trans (R'.equiv b).asEquivalence.symm
  let mk : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, P.obj b →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  let componentEquiv (b : Scheme.{u}ᵒᵖ) : R.space.obj b ≃ R'.space.obj b := {
    toFun := fun x => pt R'.space ((pointEquiv b).functor.obj (mk x))
    invFun := fun y => pt R.space ((pointEquiv b).inverse.obj (mk y))
    left_inv := fun x => (hom_eq R.space ((pointEquiv b).unitIso.app (mk x)).hom).symm
    right_inv := fun y => hom_eq R'.space ((pointEquiv b).counitIso.app (mk y)).hom }
  have comparison {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor ⋙ (pointEquiv b').functor) ≅
        ((pointEquiv b).functor ⋙ ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).map u.toLoc).toFunctor) := by
    let X := ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor
    let Y := ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).map u.toLoc).toFunctor
    let Q := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u
    let A := R.equiv b
    let A' := R.equiv b'
    let B := R'.equiv b
    let B' := R'.equiv b'
    letI : B.IsEquivalence := R'.isEquivalence b
    letI : B'.IsEquivalence := R'.isEquivalence b'
    let leftTo : ((X ⋙ (pointEquiv b').functor) ⋙ B') ≅ (X ⋙ A') := by
      simp only [pointEquiv, Equivalence.trans_functor, Equivalence.symm_functor]
      exact Functor.isoWhiskerRight (Functor.associator X A' _).symm B' ≪≫
        Functor.associator (X ⋙ A') _ _ ≪≫
        Functor.isoWhiskerLeft (X ⋙ A') B'.asEquivalence.counitIso ≪≫
        Functor.rightUnitor (X ⋙ A')
    let rightTo : (((pointEquiv b).functor ⋙ Y) ⋙ B') ≅ (A ⋙ Q) := by
      simp only [pointEquiv, Equivalence.trans_functor, Equivalence.symm_functor]
      exact Functor.associator (A ⋙ _) Y B' ≪≫
        Functor.isoWhiskerLeft (A ⋙ _) (R'.naturality u) ≪≫
        Functor.associator A _ (B ⋙ Q) ≪≫
        Functor.isoWhiskerLeft A (Functor.associator _ B Q).symm ≪≫
        Functor.isoWhiskerLeft A (Functor.isoWhiskerRight B.asEquivalence.counitIso Q) ≪≫
        Functor.isoWhiskerLeft A (Functor.leftUnitor Q)
    exact Functor.fullyFaithfulCancelRight B' (leftTo ≪≫ R.naturality u ≪≫ rightTo.symm)
  let e : R.space ≅ R'.space := NatIso.ofComponents
    (fun b => Equiv.toIso (componentEquiv b)) (by
      intro b b' u
      ext x
      change componentEquiv b' (R.space.map u x) = R'.space.map u (componentEquiv b x)
      exact hom_eq R'.space ((comparison u).app (mk x)).hom)
  refine ⟨e, ?_⟩
  ext b x
  change pt (yoneda.obj T) ((R'.equiv b).obj (mk (componentEquiv b x))).snd =
    pt (yoneda.obj T) ((R.equiv b).obj (mk x)).snd
  let B := R'.equiv b
  let BEquiv := @Functor.asEquivalence _ _ _ _ B (R'.isEquivalence b)
  exact hom_eq (yoneda.obj T) (BEquiv.counitIso.app ((R.equiv b).obj (mk x))).hom.snd

end HodgeAtoms.Stack
