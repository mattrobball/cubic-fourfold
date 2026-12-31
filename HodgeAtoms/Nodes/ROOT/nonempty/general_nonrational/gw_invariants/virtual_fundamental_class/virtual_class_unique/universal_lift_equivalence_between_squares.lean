module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_equivalence_descent

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Two absolute universal target lifts over two stable-map comparison squares give a fibrewise
equivalence between the two curve two-fibre products, compatible with the first projections to
the moduli stack and carrying the second target map to the first. -/
theorem universal_lift_self_equivalence_between_squares
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C B' C' : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B')
    (q' : StackInGroupoids.Hom C' B')
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (h' : StackInGroupoids.Hom C' (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (F' : StackInGroupoids.Hom (twoFibreProductStack p' q') (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hF' : IsUniversalStableMapTargetAbsoluteLift Y n β p' q' h' F') :
    ∃ theta : StackInGroupoids.Hom (twoFibreProductStack p q)
        (twoFibreProductStack p' q'),
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (theta.app T).toFunctor.IsEquivalence) ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack p q).toSchPseudofunctor)
          (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
        (theta.vcomp (TauCeti.Stack.twoFiberProduct.fst p' q'))
        (TauCeti.Stack.twoFiberProduct.fst p q)) ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack p q).toSchPseudofunctor)
          (G := (schemeStack Y.scheme).toSchPseudofunctor))
        (theta.vcomp F') F) := by
  obtain ⟨eAbs, eAbs₀, heAbs, heAbs₀, hproj, htarget⟩ :=
    isUniversalStableMapTargetAbsoluteLift_both Y n β p q h F hF p' q' h' F' hF'
  have heAbs' : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (eAbs.app T).toFunctor.IsEquivalence := by
    rintro ⟨T⟩
    cases T with
    | op S => exact heAbs S
  have heAbs₀' : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (eAbs₀.app T).toFunctor.IsEquivalence := by
    rintro ⟨T⟩
    cases T with
    | op S => exact heAbs₀ S
  obtain ⟨theta, hEq, _hcomp, hcancel⟩ :=
    lift_equivalence_descent eAbs eAbs₀ heAbs' heAbs₀'
  refine ⟨theta, hEq, ?_, ?_⟩
  · exact hcancel (TauCeti.Stack.twoFiberProduct.fst p q)
      (TauCeti.Stack.twoFiberProduct.fst p' q') hproj
  · exact hcancel F F' htarget

end HodgeAtoms.Stack
