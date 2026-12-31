module

public import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
import all HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split

public noncomputable section

open CategoryTheory
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- Evaluate the Čech correction at the chosen pair of ring sections. -/
theorem cechCotangentCochainSplit_eq {W U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))] :
    cechCotangentCochainSplit t p₁ p₂ d hd₁ hd₂ ht =
      let P := cechRingedSplitPair t p₁ p₂ d hd₁ hd₂ ht
      let i := structureSheafSectionOfRingedRetraction (Ringed p₁) (Ringed d) P.choose
      let j := structureSheafSectionOfRingedRetraction (Ringed p₂) (Ringed d) P.choose_spec.choose
      cotangentCochainWithSplitCorrection (Ringed t).structureMap
        i.val j.val (Ringed d).structureMap i.property j.property P.choose_spec.choose_spec.2.2 := by
  rfl

end HodgeAtoms.Stack
