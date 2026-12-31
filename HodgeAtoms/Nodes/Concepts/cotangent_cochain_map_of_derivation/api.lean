module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_cochain_map_of_derivation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import all HodgeAtoms.Nodes.Concepts.cotangent_cochain_map_of_derivation

public noncomputable section

open CategoryTheory PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Definitional unfolding of `cotangentCochainMapOfDerivation` as the degree-zero cotangent
augmentation followed by the map on coefficient modules induced by the derivation. -/
theorem cotangentCochainMapOfDerivation_eq
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    {M : SheafOfModules.{w} (ringCatSheaf B)} (d : Derivation' M.val φ.hom) :
    cotangentCochainMapOfDerivation φ d =
      (cotangentDegreeZeroAugmentation_existsUnique φ).choose ≫
        (CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf B)) 0).map
          ((sheafDifferentialPair_universal φ M).2 d).choose := by
  rfl

end HodgeAtoms.Stack
