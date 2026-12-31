module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_normalized_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data.api
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_chain_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- Part (c) of the derived Picard extension: for slice data over a derived
Picard assignment, scalar comparison data exist for every sheaf of rings and
are compatible under restriction to slices. -/
@[blueprint "derived_picard_scalar_extension"]
theorem derivedPicard_scalarExtension :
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
            ∀ (hNormHyp : ∀ (hM : Abelian (SheafOfModules.{w} O)),
                letI := hM
                letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
                ∀ (D : DerivedPicardScalarData J O (@F)) (U : C)
                  (hMU : Abelian (SheafOfModules.{w} (O.over U))),
                  letI := hMU
                  letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
                  ∀ (DU : DerivedPicardScalarData (J.over U) (O.over U) (@(slices U).map)),
                    ∃ hR changeComplex truncation,
                      D.IsNormalizedSliceData J O U (slices U) DU hR changeComplex truncation),
            ∃ hM : Abelian (SheafOfModules.{w} O),
              letI := hM
              letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
              ∃ scalar : DerivedPicardScalarData J O (@F),
                ∀ U : C, ∃ hMU : Abelian (SheafOfModules.{w} (O.over U)),
                  letI := hMU
                  letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
                  ∃ scalarOnSlice :
                      DerivedPicardScalarData (J.over U) (O.over U) (@(slices U).map),
                    scalar.IsCompatibleOnSlice J O U (F := @F) (slices U) scalarOnSlice := by
  intro Q H T h F chain hAssign hU hS hW slices O hNormHyp
  letI := hU
  letI := hS
  letI := hW
  letI : ∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    fun U => HasDerivedCategory.standard (Sheaf (J.over U) AddCommGrpCat.{w})
  haveI : HasSheafify J AddCommGrpCat.{w} := (abelianSheafification_of_slices J).1
  haveI : J.WEqualsLocallyBijective AddCommGrpCat.{w} := (abelianSheafification_of_slices J).2
  let hM : Abelian (SheafOfModules.{w} O) := inferInstance
  let hMU (U : C) : Abelian (SheafOfModules.{w} (O.over U)) := by
    haveI : HasSheafify (J.over U) AddCommGrpCat.{w} :=
      (abelianSheafification_of_slices (J.over U)).1
    haveI : (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w} :=
      (abelianSheafification_of_slices (J.over U)).2
    infer_instance
  obtain ⟨scalar, scalarOnSlices⟩ :=
    derivedPicard_scalarChainRestriction J (@F) (@chain) hAssign hU hS hW slices O hM hMU (fun D U DU => hNormHyp hM D U (hMU U) DU)
  refine ⟨hM, scalar, fun U => ?_⟩
  obtain ⟨scalarOnSlice, zero, restrict, factors, changeComplex, truncation, η,
    hEquiv, hChain, hPresentation, hSquare⟩ := scalarOnSlices U
  refine ⟨hMU U, scalarOnSlice, ?_⟩
  rw [DerivedPicardScalarData.isCompatibleOnSlice_def]
  refine ⟨zero, restrict, factors, changeComplex, truncation, η, ?_, hPresentation, hSquare⟩
  letI := hM
  letI := hMU U
  letI := HasDerivedCategory.standard (SheafOfModules.{w} O)
  letI := HasDerivedCategory.standard (SheafOfModules.{w} (O.over U))
  refine PicardStackDiagram.isNaturalRestriction_of_roofs _ _ _ factors
    (@scalar.extension.map) (@scalarOnSlice.extension.map)
    (@scalar.extension.chain) (@scalarOnSlice.extension.chain)
    scalar.extension.roofs scalarOnSlice.extension.roofs η hEquiv (@hChain) ?_
  intro K L f
  obtain ⟨P, s, hs, g, rfl⟩ := DerivedCategory.right_fac f
  exact ⟨P, s, g, hs, by simp⟩

end AbelianSheaves

end HodgeAtoms.Stack
