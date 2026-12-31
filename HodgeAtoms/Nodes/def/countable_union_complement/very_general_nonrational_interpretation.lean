module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics
public import HodgeAtoms.Nodes.«def».countable_union_complement.closed_loci
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Birational.Birational

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-
For each property of complex-valued points of the smooth parameter space, this packages its
very-general interpretation, the fiberwise non-birationality predicate over Spec ℂ, and the
proposition that the latter predicate holds very generally. The proposition is the statement being
interpreted; this definition does not prove it.
-/
@[blueprint "def.countable_union_complement.very_general_nonrational_interpretation"]
noncomputable def «def.countable_union_complement.very_general_nonrational_interpretation» :
    let M := «def.parameter_space_of_cubics»
    let PV := M.1
    let B := M.2.1
    let S := AlgebraicGeometry.Spec (CommRingCat.of ℂ)
    let BOver : CategoryTheory.Over S := CategoryTheory.Over.mk (B.ι ≫ PV.hom)
    let BPoint := AlgebraicGeometry.ComplexPoint BOver
    ((BPoint → Prop) → Prop) × (BPoint → Prop) × Prop := by
  let M := «def.parameter_space_of_cubics»
  let PV := M.1
  let B := M.2.1
  let X := M.2.2.1
  let f : X ⟶ B.toScheme := M.2.2.2
  let S := AlgebraicGeometry.Spec (CommRingCat.of ℂ)
  let BOver := CategoryTheory.Over.mk (B.ι ≫ PV.hom)
  let BPoint := AlgebraicGeometry.ComplexPoint BOver
  let veryGeneral : (BPoint → Prop) → Prop := fun P =>
    ∃ U : Set B.toScheme,
      «def.countable_union_complement.closed_loci».{0, u} B.toScheme U ∧
        ∀ b : BPoint, AlgebraicGeometry.Point.underlying b ∈ U → P b
  let notBirationalToProjectiveFourSpace : BPoint → Prop := fun b =>
    ¬ AlgebraicGeometry.Scheme.BirationalOver
      (pullback.snd f b.left)
      (ProjectiveSpace.toBase (Fin 5) S)
  exact ⟨veryGeneral, notBirationalToProjectiveFourSpace,
    veryGeneral notBirationalToProjectiveFourSpace⟩
