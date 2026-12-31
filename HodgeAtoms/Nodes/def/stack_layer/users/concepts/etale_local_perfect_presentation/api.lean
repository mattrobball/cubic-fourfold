module

public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Unfolding characterization of `etaleLocalPerfectPresentation`. -/
theorem etaleLocalPerfectPresentation_iff
    (X : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
    (K : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X))) (a b : ℤ) :
    etaleLocalPerfectPresentation X K a b ↔
      ∃ (I : Type (u + 2)) (U : I → AlgebraicSpaceEtaleObject X),
        (etaleTopology X).CoversTop U ∧
        ∀ i, IsAffineEtaleObject (U i) ∧
          ∃ E : CochainComplex (SheafOfModules.{u + 1} ((structureSheaf X).over (U i))) ℤ,
            (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n)) ∧
            (∀ n : ℤ, a ≤ n → n ≤ b →
              SheafOfModules.isFiniteLocallyFree ((structureSheaf X).over (U i)) (E.X n)) ∧
            Nonempty ((Localization.lift
                (((SheafOfModules.overFunctor.{u + 1} (structureSheaf X) (U i)).mapHomologicalComplex
                  (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
                (sliceRestriction_inverts_quasiIso X (U i)) DerivedCategory.Q).obj K ≅
              (DerivedCategory.Q (C := SheafOfModules.{u + 1} ((structureSheaf X).over (U i)))).obj E) := by
  rfl

end HodgeAtoms.Stack
