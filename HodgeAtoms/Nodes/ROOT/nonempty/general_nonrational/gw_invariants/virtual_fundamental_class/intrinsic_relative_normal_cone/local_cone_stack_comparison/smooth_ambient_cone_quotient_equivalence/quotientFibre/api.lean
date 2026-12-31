module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- The base extracted by `fiberBase` is the slice-extension base. -/
lemma fiberBase_eq_g {T : Scheme.{0}} (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    S.fiberBase a = SliceExtension.g (F := S.Q₀) a := by
  rfl

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
