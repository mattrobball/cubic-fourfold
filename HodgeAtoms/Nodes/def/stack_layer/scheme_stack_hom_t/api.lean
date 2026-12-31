module

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t
import all HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for `schemeStackHomT`. -/
theorem schemeStackHomT_def {T : Scheme.{u}} (S : Scheme.{u}) (f : S ⟶ T) :
    schemeStackHomT S f =
      ⟨f, eqToHom (ULift.ext (Discrete.ext (Category.comp_id f).symm))⟩ := by
  rfl

/-- The base component of `schemeStackHomT S f` is `f`. -/
theorem schemeStackHomT_base {T : Scheme.{u}} (S : Scheme.{u}) (f : S ⟶ T) :
    (schemeStackHomT S f).base = f := by
  rfl

end HodgeAtoms.Stack
