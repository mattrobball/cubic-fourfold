module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_extension
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_diagram_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_extension_of_diagrams
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_data_existence

public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section ScalarData

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- There are scalar comparison data whose scalar Picard extension is coherent. -/
@[blueprint "derived_picard_scalar_data_extension_coherent"]
theorem derivedPicard_scalarDataExtensionCoherent :
    let Q := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})
    let H := derivedPicardDiagram J
    let T : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤
        Arrow (Sheaf J AddCommGrpCat.{w}) :=
      transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive)
    let h : ∀ K, (H K).Transition := fun K => by
      change (PicardStackDiagram.ofArrow J _).Transition
      exact @quotientPicardRestriction _ _ J _ _ _
    ∀ (F : PicardStackDiagram.LocalizedMaps H h Q.obj)
      (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
      (_ : IsDerivedPicardAssignment J T Q H h (@F) (@chain)),
      ∀ O : Sheaf J RingCat.{w},
        ∀ (hM : Abelian (SheafOfModules.{w} O)),
          letI := hM
          letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
          ∃ D : DerivedPicardScalarData J O (@F),
            CoherentScalarPicardExtension D.extension := by
  intro Q H T h F chain hAssign O hM
  letI := hM
  letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
  letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
  choose H' h' η hscalar using fun K : CochainComplex (SheafOfModules.{w} O) ℤ =>
    scalarPicard_diagramExists J O ((goodTruncationArrow (SheafOfModules.{w} O)).obj K)
  obtain ⟨E, -, -, -, hcoh⟩ := scalarPicard_extensionOfDiagrams J O H' h' η hscalar
  obtain ⟨D, hD⟩ := derivedPicard_scalarDataExistence J (@F) (@chain) hAssign O hM E
  exact ⟨D, (eq_of_heq hD).symm ▸ hcoh⟩

end ScalarData

end HodgeAtoms.Stack
