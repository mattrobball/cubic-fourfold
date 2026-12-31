module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_chain_coherence
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_localize_chain.slice_map_derived_factorization
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_localize_chain.slice_compatibility_of_roofs

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

set_option quotPrecheck false in
set_option hygiene false in
local notation "restrictionFamily[" site ", " abelian "]" =>
  (fun K : @CochainComplex (Sheaf site AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (abelian).toPreadditive) ℤ _ _ =>
    (show (derivedPicardDiagram site K).Transition from by
      change (PicardStackDiagram.ofArrow site _).Transition
      exact @quotientPicardRestriction _ _ site _ _ _))

variable [hSlice : ∀ U : C, Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ (U : C) (V : Over U), HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ (U : C) (V : Over U), ((J.over U).over V).WEqualsLocallyBijective (Type w)]

/-- Successive restriction comparisons natural on chain maps extend to
derived maps. -/
@[blueprint "derived_picard_slice_localize_chain"]
theorem DerivedPicardSliceData.isCompatible_of_hasChainCoherence
    {F : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram J) (restrictionFamily[J, hA])
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj}
    (slices : ∀ U : C, DerivedPicardSliceData J U (@F))
    (hSlices : DerivedPicardSliceData.HasChainCoherence J (F := @F) slices) :
    DerivedPicardSliceData.IsCompatible J (F := @F) slices := by
  rw [DerivedPicardSliceData.isCompatible_def]
  intro U V f
  have hDerived := sliceMap_hasDerivedFactorization J f
  refine Exists.elim hDerived ?_
  intro RD hFac
  refine Nonempty.elim hFac ?_
  intro fac
  let chainU : PicardStackDiagram.LocalizedMaps (derivedPicardDiagram (J.over U))
      (restrictionFamily[J.over U, hSlice U]) id := by
    intro K L g
    change K ⟶ L at g
    with_reducible exact @(slices U).chain K L g
  with_reducible
    apply sliceRestrictionCompatibility_of_roofs (RD := RD) (fac := fac) (chainU := @chainU)
  · have hU := (slices U).assignment.2.2
    exact hU
  · have hV := (slices V).assignment.2.2
    exact hV
  · intro K L g
    obtain ⟨P, s, hs, t, rfl⟩ := DerivedCategory.right_fac g
    exact ⟨P, s, t, hs, by simp⟩
  · have hChain := hSlices f
    exact hChain

end AbelianSheaves

end HodgeAtoms.Stack
