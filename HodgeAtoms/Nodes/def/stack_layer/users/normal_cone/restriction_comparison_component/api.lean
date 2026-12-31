module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component

public section

open CategoryTheory Opposite

universe w v u

namespace HodgeAtoms.Stack

/-- The restriction comparison component carries the canonical map from the restricted source
torsor to the restriction of the canonical map into the contracted-product torsor. -/
@[blueprint "restriction_comparison_component_toMap"]
theorem QuotientObject.restrictionComparisonComponent_toMap
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {U V : C}
    {d : A ⟶ B} {d' : A' ⟶ B'} (φ₀ : A ⟶ A') (φ₁ : B ⟶ B')
    (comm : d ≫ φ₁ = φ₀ ≫ d') (g : V ⟶ U)
    (x : sliceQuotientObjects J A B d U) :
    Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map
      ((J.overPullback AddCommGrpCat V).map φ₀))
        ((QuotientObject.pullbackFunctor J A B d g).obj x).torsor ≫
      (QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm g x).hom.toIso.hom.hom =
    (J.overMapPullback (Type w) g).map
      (Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        ((J.overPullback AddCommGrpCat U).map φ₀)) x.torsor) := by
  exact Sheaf.Torsor.toMap_mapLift _ _

end HodgeAtoms.Stack
