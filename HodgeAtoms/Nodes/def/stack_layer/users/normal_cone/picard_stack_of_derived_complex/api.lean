module
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_derived_complex
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_derived_complex
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_complex.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data.api
public section

universe w v u

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The Picard stack of a derived abelian sheaf is a stack. -/
theorem picardStackOfDerivedComplex_isStack {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [Abelian (Sheaf J AddCommGrpCat.{w})]
    [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
    (K : DerivedCategory (Sheaf J AddCommGrpCat.{w})) :
    (picardStackOfDerivedComplex J K).IsStack J := by
  unfold picardStackOfDerivedComplex
  exact picardStackOfComplex_isStack J _

/-- Each fibre of the Picard stack of a derived complex is a groupoid. -/
theorem picardStackOfDerivedComplex_isGroupoid {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [Abelian (Sheaf J AddCommGrpCat.{w})]
    [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
    (K : DerivedCategory (Sheaf J AddCommGrpCat.{w})) (U : C) :
    IsGroupoid ((picardStackOfDerivedComplex J K).obj ⟨Opposite.op U⟩) := by
  unfold picardStackOfDerivedComplex
  exact picardStackOfComplex_isGroupoid J _ U

/-- A cast of a cochain complex along the uniqueness of zero morphisms is the transport of
zero morphisms. -/
private theorem cast_cochainComplex_eq_transport {A : Type*} [Category* A]
    (z₁ z₂ : Limits.HasZeroMorphisms A)
    (X : @HomologicalComplex ℤ A _ z₂ (.up ℤ)) :
    cast (show @HomologicalComplex ℤ A _ z₂ (.up ℤ) =
        @HomologicalComplex ℤ A _ z₁ (.up ℤ) by
      congr 1
      exact Subsingleton.elim _ _) X =
      (transportComplexZero z₂ z₁).obj X := by
  obtain rfl : z₂ = z₁ := Subsingleton.elim _ _
  rfl

/-- The Picard stack of a derived complex is the quotient diagram of the chosen
representative. -/
theorem picardStackOfDerivedComplex_eq_diagram {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [Abelian (Sheaf J AddCommGrpCat.{w})]
    [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    (K : DerivedCategory (Sheaf J AddCommGrpCat.{w})) :
    picardStackOfDerivedComplex J K =
      (derivedPicardDiagram J
        ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).objPreimage K)).diagram := by
  unfold picardStackOfDerivedComplex picardStackOfComplex derivedPicardDiagram
    transportedGoodTruncationArrow
  dsimp only [Function.comp_apply]
  rw [cast_cochainComplex_eq_transport]
  simp only [← Functor.comp_obj]

end HodgeAtoms.Stack
