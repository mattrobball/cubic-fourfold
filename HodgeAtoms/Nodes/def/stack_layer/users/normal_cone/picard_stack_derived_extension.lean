module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_normalized_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_site
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension_assignment_slice_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension_scalar_part

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The Picard stack of good truncation extends to derived roofs and commutes with
slice restriction. For each sheaf of rings it admits scalar diagrams presenting the
truncated module quotients, with a pointwise natural isomorphism to multiplication
pushforward and a restriction comparison lifting the additive slice comparison. -/
@[blueprint "def.stack_layer.users.normal_cone.picard_stack_derived_extension"]
theorem picardStack_derivedExtension :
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
    ∃ (F : PicardStackDiagram.LocalizedMaps H h Q.obj)
      (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)),
      IsDerivedPicardAssignment J T Q H h (@F) (@chain) ∧
        ∃ (hU : ∀ U : C, Abelian (Sheaf (J.over U) AddCommGrpCat.{w}))
          (hS : ∀ (U : C) (V : Over U), HasWeakSheafify ((J.over U).over V) (Type w))
          (hW : ∀ (U : C) (V : Over U), ((J.over U).over V).WEqualsLocallyBijective (Type w)),
          letI := hU
          letI := hS
          letI := hW
          letI : ∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}) :=
            fun U => HasDerivedCategory.standard (Sheaf (J.over U) AddCommGrpCat.{w})
          ∃ slices : ∀ U : C, DerivedPicardSliceData J U (@F),
            DerivedPicardSliceData.IsCompatible J (F := @F) slices ∧
            ∀ O : Sheaf J RingCat.{w},
              ∃ hM : Abelian (SheafOfModules.{w} O),
                letI := hM
                letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
                ∃ scalar : DerivedPicardScalarData J O (@F),
                  ∀ U : C, ∃ hMU : Abelian (SheafOfModules.{w} (O.over U)),
                    letI := hMU
                    letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
                    ∃ scalarOnSlice :
                        DerivedPicardScalarData (J.over U) (O.over U) (@(slices U).map),
                      scalar.IsCompatibleOnSlice J O U (F := @F) (slices U) scalarOnSlice ∧
                        ∃ hR changeComplex truncation,
                          scalar.IsNormalizedSliceData J O U (slices U) scalarOnSlice
                            hR changeComplex truncation := by
  intro Q H T h
  obtain ⟨hAbelian, hS, hW⟩ := derivedPicard_sliceSite J
  let hU (U : C) := Classical.choice (hAbelian U)
  letI := hU
  letI := hS
  letI := hW
  letI hDerSlice : ∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    hasDerivedCategorySliceStandard J
  obtain ⟨F, chain, hAssign, FU, chainU, hAssignU, slices, hCanon, hCompat⟩ :=
    picardStack_derivedExtension_assignmentSliceData (J := J)
  refine ⟨F, chain, hAssign, hU, hS, hW, slices, hCompat, fun O => ?_⟩
  with_reducible exact @picardStack_derivedExtension_scalarPart C _ J _ _ _ _ hU hS hW F chain hAssign FU chainU hAssignU slices hCanon O

end AbelianSheaves

end HodgeAtoms.Stack
