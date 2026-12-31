module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.QuotientDerivedPullbackDescentData
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_whisker
public import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_cocycle

public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The chosen quotient label together with its unit and multiplication identities. -/
theorem quotientLabel_exists_with_laws {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let X : StackInGroupoids.{u} := YOver.X
    let Z : StackInGroupoids.{u} := (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X
    let P : StackInGroupoids.{u} := (groupSchemeActionProduct T.X YOver).X
    let W : StackInGroupoids.{u} := tripDom (S := S) (G := T.X) YOver.toBase
    let q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
      (coherentStackQuotientAtlas T Q).left
    let p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      groupSchemeActionProjectionPseudofunctor T.X YOver
    let action := trivialDmStackGroupAction T Y
    ∃ label : (p ≫ q) ≅ (p ≫ q),
    (quotientLabelledInertia_exists T triv Q).choose_spec.choose_spec.choose = label ∧
    Bicategory.whiskerLeftIso action.unitMap label = Iso.refl _ ∧
    let πY : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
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
        τ d₀ (show action.faceDrop ≫ p = πY from action.faceDrop_snd) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · exact quotientLabel_unit_whisker r Y triv Q
  · exact quotientLabel_cocycle_whisker r Y triv Q

end HodgeAtoms
