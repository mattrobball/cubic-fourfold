module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.QuotientDerivedPullbackDescentData
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.splitTorusQuotientPullback
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.splitTorusQuotientPullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_support


public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The quotient pullback is inclusion followed by smooth atlas restriction. -/
theorem splitTorusQuotientPullback_eq {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (Q : CoherentStackActionQuotient A)
    (hQ : IsAlgebraicStack
      (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth)
      (coherentStackQuotientAtlas (splitTorusOver S (ULift.{u} (Fin r))) Q).left) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let X := YOver.X
    let Z := (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X
    let q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := (coherentStackQuotientAtlas T Q).left
    splitTorusQuotientPullback r hY Q hQ hq =
      (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).ι ⋙
      smoothAtlasDerivedRestriction q hq hY := by
  exact Eq.refl _

/-- An intertwining automorphism followed by inverse action transport gives
the required label compatibility for the canonical atlas pullback. -/
theorem quotientDescentMatchesLabel_of_intertwines {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A)
    (hQ : IsAlgebraicStack
      (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth)
      (coherentStackQuotientAtlas (splitTorusOver S (ULift.{u} (Fin r))) Q).left) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let X := YOver.X
    let Z := (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X
    let P := (groupSchemeActionProduct T.X YOver).X
    let hP := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := (coherentStackQuotientAtlas T Q).left
    let p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      groupSchemeActionProjectionPseudofunctor T.X YOver
    let F := (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).ι ⋙
      smoothAtlasDerivedRestriction q hq hY
    let L := dmStackDerivedPullback p hY hP
    let a := (trivialDmStackGroupAction T Y).smul
    let e : a = p := trivialDmStackGroupAction_smul_eq_proj T Y
    ∀ (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q)),
      let chosen := (quotientLabelledInertia_exists (splitTorusOver S (ULift.{u} (Fin r))) triv Q).choose_spec.choose_spec.choose
      ∀ (label : (p ≫ q) ≅ (p ≫ q)), chosen = label →
      let θ := smoothDerivedRestrictionAutomorphism hpq hP label
      let κ := smoothDerivedRestrictionComposition p q hq hpq hY hP
      let B := fun E : EquivariantQcohDerivedCategory T Q hQ =>
        dmStackDerivedPullbackEqualityAppIso a p e hY hP (F.obj E)
      ∀ (α : ∀ E : EquivariantQcohDerivedCategory T Q hQ, L.obj (F.obj E) ≅ L.obj (F.obj E)),
        (∀ E : EquivariantQcohDerivedCategory T Q hQ, IsIso (κ.app E.obj)) →
        (∀ E, (α E).hom ≫ κ.app E.obj = κ.app E.obj ≫ θ.hom.app E.obj) →
        QuotientDescentMatchesLabel r Y hY triv Q hQ hq F (splitTorusQuotientPullback_eq r Y hY Q hQ hq).symm hpq
          (fun E => α E ≪≫ (B E).symm) := by
  intro T YOver X Z P hP q p F L a e hpq chosen label hl θ κ B α hκ hα
  unfold QuotientDescentMatchesLabel
  intro chosen' θ' κ' L' a' e' E K β cmp
  have hb : β = α E := by
    change (α E ≪≫ (B E).symm) ≪≫ B E = α E
    rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  have hm : cmp = κ.app E.obj := by
    unfold cmp
    rw [eqToHom_self_eq_id, Category.id_comp]
  rw [hb, hm]
  refine ⟨hκ E, ?_⟩
  have hj := congrArg (smoothDerivedRestrictionAutomorphism hpq hP) hl
  exact (hα E).trans (congrArg (fun z => κ.app E.obj ≫ z.hom.app E.obj) hj.symm)

end HodgeAtoms
