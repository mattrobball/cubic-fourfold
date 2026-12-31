module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cech_ringed_split_pair
public import HodgeAtoms.Nodes.Concepts.cotangent_cochain_with_split_correction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public noncomputable section

open CategoryTheory
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- The diagonal-corrected cotangent complex for a split pair of maps of
semisimplicial algebraic spaces. -/
@[blueprint "cech_cotangent_cochain_split"]
def cechCotangentCochainSplit {W U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))] :
    CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U))) ℤ := by
  let P := cechRingedSplitPair t p₁ p₂ d hd₁ hd₂ ht
  let i := structureSheafSectionOfRingedRetraction (Ringed p₁) (Ringed d) P.choose
  let j := structureSheafSectionOfRingedRetraction (Ringed p₂) (Ringed d) P.choose_spec.choose
  exact cotangentCochainWithSplitCorrection.{u + 1}
    (C := SimplicialSpaceEtaleSite U) (J := SimplicialSpaceEtaleSite.topology U)
    (Ringed t).structureMap
    i.val j.val (Ringed d).structureMap i.property j.property P.choose_spec.choose_spec.2.2

/-- The projection from the corrected Čech complex to the cotangent complex of `t`. -/
def cechCotangentCochainSplit.toCotangent {W U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))] :
    cechCotangentCochainSplit t p₁ p₂ d hd₁ hd₂ ht ⟶
      cotangentCochainComplexOfSheafMap.{u + 1} (Ringed t).structureMap :=
  let P := cechRingedSplitPair t p₁ p₂ d hd₁ hd₂ ht
  let i := structureSheafSectionOfRingedRetraction (Ringed p₁) (Ringed d) P.choose
  let j := structureSheafSectionOfRingedRetraction (Ringed p₂) (Ringed d) P.choose_spec.choose
  cotangentCochainWithSplitCorrection.toCotangent.{u + 1}
    (C := SimplicialSpaceEtaleSite U) (J := SimplicialSpaceEtaleSite.topology U)
    (Ringed t).structureMap
    i.val j.val (Ringed d).structureMap i.property j.property P.choose_spec.choose_spec.2.2

end HodgeAtoms.Stack
