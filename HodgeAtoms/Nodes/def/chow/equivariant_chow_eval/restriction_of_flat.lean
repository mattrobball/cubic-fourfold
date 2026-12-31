module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.restriction_flat

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

/-- The change of group map for an equivariant stack that is only equal to the restricted one. -/
theorem exists_changeGroupMap_of_eq (ρ : T ⟶ T) (X Y : AffineEquivariantDMStack ℂ 1)
    (hY : X.restrictGroup ρ = Y)
    (cX : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
      (stackActionQuotientSliceStack T X.stack X.action).val).action) :
    ∃ δ : StackOver.Hom (stackActionQuotient T Y.stack Y.action)
        (stackActionQuotient T X.stack X.action),
      HEq δ (stackActionQuotientChangeGroupMap T ρ X.stack X.action cX) := by
  subst hY
  exact ⟨_, HEq.rfl⟩

/-- A class whose value at one good pair is the flat pullback, along a map over the change of
group, of the value of a class for the larger action is the homological restriction. -/
theorem equivariantChowRestriction_heq_of_flat (ρ : T ⟶ T) (X Y : AffineEquivariantDMStack ℂ 1)
    (hY : X.restrictGroup ρ = Y)
    (cX : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
      (stackActionQuotientSliceStack T X.stack X.action).val).action)
    (hcX : IsTorsorQuotientCoconeEvaluationId T X.stack
      (stackActionQuotientSliceStack T X.stack X.action) X.action cX (𝟙 _))
    {i j : ℤ} (hij : i = j) (hX₀ : Nonempty (GeometricPoint X.toStackOver.X))
    (hY₀ : Nonempty (GeometricPoint Y.toStackOver.X))
    (a : EdidinGrahamStablePair (K := ℂ) 1 j Y.toStackOver.chowDimension)
    (b : EdidinGrahamStablePair (K := ℂ) 1 i X.toStackOver.chowDimension)
    (q : StackOver.Hom (a.mixed (qMap Y)) (b.mixed (qMap X)))
    (hq : IsFlatMorphismDMStacks q.left) (s : ℕ) (dq : IsPureRelativeDimensionDMStacks q.left s)
    (hs : b.pair.dimension + s = a.pair.dimension)
    (δ : StackOver.Hom (stackActionQuotient T Y.stack Y.action)
        (stackActionQuotient T X.stack X.action))
    (hδ : HEq δ (stackActionQuotientChangeGroupMap T ρ X.stack X.action cX))
    (cell : Nonempty ((q.left ≫ (b.toQuotient (qMap X)).left :
        (a.mixed (qMap Y)).X.toSchPseudofunctor ⟶
          (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor) ≅
      (a.toQuotient (qMap Y)).left ≫ δ.left))
    (x : EquivariantChowGroup X i) (y : EquivariantChowGroup Y j)
    (h : HEq (equivariantChowEval Y j hY₀ a y)
      (rationalChowFlatPullback ((Y.comparisons j).mixedDM a)
        ((X.comparisons i).mixedDM b) q hq s dq _ (equivariantChowEval X i hX₀ b x))) :
    HEq (equivariantChowHomologicalRestriction ρ X i x) y := by
  subst hij
  subst hY
  obtain rfl := eq_of_heq hδ
  have h' := equivariantChowRestriction_eval_flat ρ X cX hcX i hX₀ hY₀ a b q hq s dq hs cell x
  exact heq_of_eq ((equivariantChowEval (X.restrictGroup ρ) i hY₀ a).injective
    (eq_of_heq (h'.trans h.symm)))

end HodgeAtoms.Stack
