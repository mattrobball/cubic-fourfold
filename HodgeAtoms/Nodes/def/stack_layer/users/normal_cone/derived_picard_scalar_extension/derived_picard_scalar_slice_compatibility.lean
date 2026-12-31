module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_chain_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_normalized_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_data_extension_coherent
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_chain_from_premises
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_extension

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- Given coherent scalar comparison data, slice comparison data with chain compatibility exist. -/
@[blueprint "derived_picard_scalar_slice_compatibility"]
theorem derivedPicard_scalarSliceCompatibility :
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
      (hAssign : IsDerivedPicardAssignment J T Q H h (@F) (@chain)),
      ∀ (hU : ∀ U : C, Abelian (Sheaf (J.over U) AddCommGrpCat.{w}))
        (hS : ∀ (U : C) (V : Over U), HasWeakSheafify ((J.over U).over V) (Type w))
        (hW : ∀ (U : C) (V : Over U), ((J.over U).over V).WEqualsLocallyBijective (Type w)),
        letI := hU
        letI := hS
        letI := hW
        letI : ∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}) :=
          fun U => HasDerivedCategory.standard (Sheaf (J.over U) AddCommGrpCat.{w})
        ∀ (slices : ∀ U : C, DerivedPicardSliceData J U (@F)),
          ∀ O : Sheaf J RingCat.{w},
            ∀ (hM : Abelian (SheafOfModules.{w} O))
              (hMU : ∀ U : C, Abelian (SheafOfModules.{w} (O.over U))),
              letI := hM
              letI := hMU
              letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
              letI : ∀ U : C, HasDerivedCategory (SheafOfModules.{w} (O.over U)) :=
                fun U => HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
              ∀ (D : DerivedPicardScalarData J O (@F)),
                ∀ (_ : CoherentScalarPicardExtension D.extension),
                ∀ (hNormHyp : ∀ (U : C)
                    (DU : DerivedPicardScalarData (J.over U) (O.over U) (@(slices U).map)),
                  ∃ hR changeComplex truncation,
                    D.IsNormalizedSliceData J O U (slices U) DU hR changeComplex truncation),
                ∀ U : C, ∃ DU : DerivedPicardScalarData (J.over U) (O.over U) (@(slices U).map),
                  D.IsChainCompatibleOnSlice J O U (F := @F) (slices U) DU := by
  intro Q H T h F chain hAssign hU hS hW slices O hM hMU
  letI := hU
  letI := hS
  letI := hW
  letI : ∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    fun U => HasDerivedCategory.standard (Sheaf (J.over U) AddCommGrpCat.{w})
  letI := hM
  letI := hMU
  letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
  letI : ∀ U : C, HasDerivedCategory (SheafOfModules.{w} (O.over U)) :=
    fun U => HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
  intro D hcoh hNormHyp U
  letI := hU U
  letI := hS U
  letI := hW U
  letI := hMU U
  obtain ⟨DU, hcohU⟩ := derivedPicard_scalarDataExtensionCoherent (J.over U)
    (@(slices U).map) (@(slices U).chain) (slices U).assignment (O.over U) (hMU U)
  obtain ⟨hR, changeComplex, truncation, hNorm⟩ := hNormHyp U DU
  exact ⟨DU, derivedPicard_scalarSliceChainFromPremises J O U D (slices U) DU hcoh hcohU
    hR changeComplex truncation hNorm⟩

end AbelianSheaves

end HodgeAtoms.Stack
