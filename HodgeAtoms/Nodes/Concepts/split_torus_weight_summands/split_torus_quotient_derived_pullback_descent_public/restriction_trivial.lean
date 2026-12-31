module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.QuotientDerivedPullbackDescentData
public import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian


public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_derived_restriction_two_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.restriction_action

public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- A label satisfying the three-face identity for the trivial action gives the
derived cocycle for restriction along an arbitrary smooth representable map. -/
theorem trivialAction_restriction_cocycle {S : Scheme.{u}} (T : Grp (Over S))
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    {Z : StackInGroupoids.{u}}
    (q : (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) :
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let X := YOver.X
    let P := (groupSchemeActionProduct T.X YOver).X
    let W := tripDom (S := S) (G := T.X) YOver.toBase
    let p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      groupSchemeActionProjectionPseudofunctor T.X YOver
    let action := trivialDmStackGroupAction T Y
    ∀ (label : (p ≫ q) ≅ (p ≫ q)),
    (let πY : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
       TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := T.X))
         YOver.toBase
     let d₀ : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor := action.faceDrop
     let d₁ : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor := action.mulWhisker
     let d₂ : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor := action.assoc.vcomp action.actWhisker
     let σ : ∀ (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (_ : d ≫ p = πY),
         (πY ≫ q) ≅ (d ≫ (p ≫ q)) :=
       fun d h => eqToIso (congrArg (· ≫ q) h.symm) ≪≫ Bicategory.associator d p q
     let τ : ∀ (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (_ : d ≫ p = πY),
         (πY ≫ q) ≅ (πY ≫ q) :=
       fun d h => σ d h ≪≫ Bicategory.whiskerLeftIso d label ≪≫ (σ d h).symm
     τ d₁ (show action.mulWhisker ≫ p = πY from action.mulWhisker_snd) =
       τ d₂ ((trivialAction_actWhisker_snd T Y).trans action.faceDrop_snd) ≪≫
         τ d₀ (show action.faceDrop ≫ p = πY from action.faceDrop_snd)) →
    let π : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := T.X)) YOver.toBase
    ∀ (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hW : IsDeligneMumford W)
      (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
      (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
      (_hπ : IsRepresentableWith (HoldsViaSome @Smooth) π)
      (e : action.smul = p)
      (hd : action.faceDrop ≫ action.smul = (action.assoc ≫ action.actWhisker) ≫ p),
      ∀ E : (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).FullSubcategory,
        let K := (smoothAtlasDerivedRestriction q hq hX).obj E.obj
        let L := dmStackDerivedPullback p hX hP
        let κ := smoothDerivedRestrictionComposition p q hq hpq hX hP
        ∀ (α : L.obj K ≅ L.obj K),
          α.hom ≫ κ.app E.obj = κ.app E.obj ≫
            (smoothDerivedRestrictionTwoIso hpq hpq hP label).hom.app E.obj →
          ∀ (K' : DerivedCategory.{u + 1} (DifferentialStackModules X))
            (β : L.obj K' ≅ (dmStackDerivedPullback action.smul hX hP).obj K'),
            K' = K →
            HEq β (α ≪≫ (dmStackDerivedPullbackEqualityAppIso action.smul p e hX hP K).symm) →
            (dmStackDerivedPullback action.mulWhisker hP hW).mapIso β =
              actionGroupoidCocycleIso S T.X hX action K' hP inferInstance hW inferInstance hd β := by
  intro YOver X P W p action label hc π hX hP hW hq hpq hπ e hd E K L κ α ht K' β hK hβ
  subst K'
  obtain rfl := eq_of_heq hβ
  exact actionGroupoidCocycle_of_restriction action hX hP hW q hq hpq e hd π hπ
    action.faceDrop_snd action.mulWhisker_snd
    ((trivialAction_actWhisker_snd T Y).trans action.faceDrop_snd) label hc E α ht

end HodgeAtoms
