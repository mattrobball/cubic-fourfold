module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison

public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} {U V : C}

/-- On a site `(C, J)` (objects in universe `u`, morphisms in universe `v`), for sheaves of
abelian groups in a common coefficient universe `w`, assuming presheaves of sets in `Type w`
admit sheafification on each slice site `(C/U, J.over U)` and a morphism of such presheaves
becomes an isomorphism after sheafification exactly when it is locally injective and locally
surjective, the natural restriction comparison acts by the objectwise comparison. -/
@[blueprint "HodgeAtoms.Stack.QuotientObject.restrictionPullbackComparison_hom_app"]
theorem QuotientObject.restrictionPullbackComparison_hom_app {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (g : V ⟶ U)
    (x : sliceQuotientObjects J A B d U) :
    (QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm g).hom.app x =
      (QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm g x).hom := by
  rfl

end HodgeAtoms.Stack
