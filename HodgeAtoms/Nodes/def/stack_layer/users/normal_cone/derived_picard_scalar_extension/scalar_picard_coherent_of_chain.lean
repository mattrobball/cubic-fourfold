module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_chain_condition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_extension
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

public section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) [hM : Abelian (SheafOfModules.{w} O)]
  [HasDerivedCategory (SheafOfModules.{w} O)]

/-- Generator laws and the chain comparison assemble into a coherent scalar
Picard extension. -/
@[blueprint "scalar_picard_coherent_of_chain"]
theorem scalarPicard_coherentOfChain :
    letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
    let T : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
        Arrow (SheafOfModules.{w} O) :=
      goodTruncationArrow (SheafOfModules.{w} O)
    let Q : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
        DerivedCategory (SheafOfModules.{w} O) :=
      DerivedCategory.Q (C := SheafOfModules.{w} O)
    ∀ (E : ScalarPicardExtensionData (X := CochainComplex (SheafOfModules.{w} O) ℤ) (D := DerivedCategory (SheafOfModules.{w} O)) T Q)
      (σ : ScalarComparisonFamily (CochainComplex (SheafOfModules.{w} O) ℤ) (DerivedCategory (SheafOfModules.{w} O)) T Q E.diagram E.transition E.comparison)
      (_ : ScalarPicardGeneratorLaws (CochainComplex (SheafOfModules.{w} O) ℤ) (DerivedCategory (SheafOfModules.{w} O)) T Q E.diagram E.transition E.comparison σ)
      (_ : ScalarPicardChainCondition (CochainComplex (SheafOfModules.{w} O) ℤ) (DerivedCategory (SheafOfModules.{w} O)) T Q E.diagram E.transition E.comparison σ E.chain),
      CoherentScalarPicardExtension E := by
  intro T Q E σ hσ hchain
  exact ⟨σ, hσ.out, hchain.out⟩

end HodgeAtoms.Stack