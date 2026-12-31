module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_chart_eval
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_chart_eval

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The scheme chart of `x : h_T ⟶ Y` is the étale chart with algebraic space `T` and structure
morphism `x`. -/
theorem nativeTestSchemeChart_eq {Y : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    nativeTestSchemeChart x hx =
      { V := AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx } := by
  rfl

end HodgeAtoms.Stack