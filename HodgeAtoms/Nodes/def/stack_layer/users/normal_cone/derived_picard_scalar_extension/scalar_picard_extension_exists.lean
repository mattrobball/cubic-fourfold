module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_extension_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_diagram_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_extension_of_diagrams

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section ScalarExtension

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) [hM : Abelian (SheafOfModules.{w} O)]
  [HasDerivedCategory (SheafOfModules.{w} O)]

/-- Scalar Picard extension data exist for the good truncation of module complexes. -/
@[blueprint "scalar_picard_extension_exists"]
theorem scalarPicard_extensionExists :
    Nonempty (ScalarPicardExtensionData
      (letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
        @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive;
        goodTruncationArrow (SheafOfModules.{w} O))
      (DerivedCategory.Q (C := SheafOfModules.{w} O))) := by
  classical
  letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
  have hchoice := fun K : CochainComplex (SheafOfModules.{w} O) ℤ =>
    scalarPicard_diagramExists J O ((goodTruncationArrow (SheafOfModules.{w} O)).obj K)
  choose H h η hscalar using hchoice
  obtain ⟨E, -, -, -, -⟩ := scalarPicard_extensionOfDiagrams J O H h η hscalar
  exact ⟨E⟩

end ScalarExtension

end HodgeAtoms.Stack
