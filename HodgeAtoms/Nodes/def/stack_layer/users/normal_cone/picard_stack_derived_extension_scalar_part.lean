module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_normalized_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.canonical_derived_picard_slice_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.canonical_slice_scalar_normalization

public section

universe w v u u_1

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory.{u_1, max u w, max (max (max (w + 1) u) w) v} (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

variable [hSlice : ∀ U : C, Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [hSliceS : ∀ (U : C) (V : Over U), HasWeakSheafify ((J.over U).over V) (Type w)]
  [hSliceW : ∀ (U : C) (V : Over U), ((J.over U).over V).WEqualsLocallyBijective (Type w)]

/-- For every `U`, the standard derived category on abelian sheaves on the
slice site `J.over U`. -/
noncomputable instance hasDerivedCategorySliceStandard :
    ∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}) :=
  fun U => HasDerivedCategory.standard (Sheaf (J.over U) AddCommGrpCat.{w})

/-- The scalar part of the derived Picard extension for slice data equal at
every `U` to the canonical derived Picard slice datum: scalar comparison data
exist on the base and, for the localized Picard maps supplied by the slice
datum at `U`, on slices; they satisfy `IsCompatibleOnSlice` for that slice
datum and are normalized against it in the sense of
`derived_picard_scalar_slice_normalized_data`. -/
@[blueprint "picard_stack_derived_extension_scalar_part"]
theorem picardStack_derivedExtension_scalarPart
    (F : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J)
      (fun K => by
        change (PicardStackDiagram.ofArrow J _).Transition
        exact @quotientPicardRestriction _ _ J _ _ _)
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj)
    (chain : ∀ {K L}, (K ⟶ L) →
      ((derivedPicardDiagram J) K).Hom ((derivedPicardDiagram J) L)
        ((fun K => by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _) K)
        ((fun K => by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _) L))
    (hAssign : IsDerivedPicardAssignment J
      (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive))
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w}))
      (derivedPicardDiagram J)
      (fun K => by
        change (PicardStackDiagram.ofArrow J _).Transition
        exact @quotientPicardRestriction _ _ J _ _ _)
      (@F) (@chain))
    (FU : ∀ U : C, PicardStackDiagram.LocalizedMaps (derivedPicardDiagram (J.over U))
      (fun _ => by
        change (PicardStackDiagram.ofArrow (J.over U) _).Transition
        exact @quotientPicardRestriction _ _ (J.over U) _ _ _)
      (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w})).obj)
    (chainU : ∀ (U : C) {K L}, (K ⟶ L) →
      ((derivedPicardDiagram (J.over U)) K).Hom ((derivedPicardDiagram (J.over U)) L)
        ((fun _ => by
          change (PicardStackDiagram.ofArrow (J.over U) _).Transition
          exact @quotientPicardRestriction _ _ (J.over U) _ _ _) K)
        ((fun _ => by
          change (PicardStackDiagram.ofArrow (J.over U) _).Transition
          exact @quotientPicardRestriction _ _ (J.over U) _ _ _) L))
    (hAssignU : ∀ U : C, IsDerivedPicardAssignment (J.over U)
      (transportedGoodTruncationArrow (A := Sheaf (J.over U) AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive))
      (DerivedCategory.Q (C := Sheaf (J.over U) AddCommGrpCat.{w}))
      (derivedPicardDiagram (J.over U))
      (fun _ => by
        change (PicardStackDiagram.ofArrow (J.over U) _).Transition
        exact @quotientPicardRestriction _ _ (J.over U) _ _ _)
      (FU U) (chainU U))
    (slices : ∀ U : C, DerivedPicardSliceData.{w, v, u, u_1, max (max u v) (w + 1)} J U (@F))
    (hCanon : ∀ U : C, slices U =
      canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign (FU U)
        (chainU U) (hAssignU U))
    (O : Sheaf J RingCat.{w}) :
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
  have hNormHyp : ∀ (hM : Abelian (SheafOfModules.{w} O)),
      letI := hM
      letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
      ∀ (D : DerivedPicardScalarData J O (@F)) (U : C)
        (hMU : Abelian (SheafOfModules.{w} (O.over U))),
        letI := hMU
        letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
        ∀ (DU : DerivedPicardScalarData (J.over U) (O.over U) (@(slices U).map)),
          ∃ hR changeComplex truncation,
            D.IsNormalizedSliceData J O U (slices U) DU hR changeComplex truncation := by
    intro hM D U hMU DU
    letI := hM
    letI := hMU
    letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
    letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
    have aux : ∀ (b : DerivedPicardSliceData J U (@F))
        (DUb : DerivedPicardScalarData (J.over U) (O.over U) (@b.map)),
        b = canonicalDerivedPicardSliceData (J := J) U (F := F) chain hAssign (FU U)
            (chainU U) (hAssignU U) →
        ∃ hR changeComplex truncation,
          D.IsNormalizedSliceData J O U b DUb hR changeComplex truncation := by
      intro b DUb hb
      subst hb
      exact canonicalSliceScalarNormalization (J := J) (@F) (@chain) hAssign
        FU chainU hAssignU O hM D U hMU DUb
    exact aux (slices U) DU (hCanon U)
  obtain ⟨hM, scalar, hScalar⟩ :=
    derivedPicard_scalarExtension J (@F) (@chain) hAssign hSlice hSliceS hSliceW slices O
      hNormHyp
  refine ⟨hM, scalar, fun U => ?_⟩
  obtain ⟨hMU, scalarOnSlice, hCompatSlice⟩ := hScalar U
  refine ⟨hMU, scalarOnSlice, hCompatSlice, ?_⟩
  obtain ⟨hR, changeComplex, truncation, hNorm⟩ := hNormHyp hM scalar U hMU scalarOnSlice
  with_reducible exact ⟨hR, changeComplex, truncation, hNorm⟩

end AbelianSheaves

end HodgeAtoms.Stack
