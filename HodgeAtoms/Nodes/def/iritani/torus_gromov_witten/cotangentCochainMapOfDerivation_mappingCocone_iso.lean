module

public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mappingCocone_iso_of_factor
public import HodgeAtoms.Nodes.Concepts.cotangent_cochain_map_of_derivation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.Concepts.cotangent_cochain_map_of_derivation.api

public section

open CategoryTheory PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- When the degree-zero cotangent augmentation is a quasi-isomorphism, the mapping cocone of
the cotangent cochain map attached to a derivation is isomorphic in the derived category to the
mapping cocone of the induced map from the relative differential sheaf to the coefficient
sheaf. -/
theorem cotangentCochainMapOfDerivation_mappingCocone_iso
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    {M : SheafOfModules.{w} (ringCatSheaf B)} (d : Derivation' M.val φ.hom)
    (hAug : IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique φ).choose)) :
    Nonempty (DerivedCategory.Q.obj
        (CochainComplex.mappingCocone (cotangentCochainMapOfDerivation φ d)) ≅
      DerivedCategory.Q.obj (CochainComplex.mappingCocone
        ((CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf B)) 0).map
          ((sheafDifferentialPair_universal φ M).2 d).choose))) := by
  let e := (cotangentDegreeZeroAugmentation_existsUnique φ).choose
  let m : (sheafDifferentialPair φ).1 ⟶ M :=
    ((sheafDifferentialPair_universal φ M).2 d).choose
  let g : (CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf B)) 0).obj
        ((sheafDifferentialPair φ).1) ⟶
      (CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf B)) 0).obj M :=
    (CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf B)) 0).map m
  have hfg : cotangentCochainMapOfDerivation φ d = e ≫ g := by
    rw [cotangentCochainMapOfDerivation_eq]
  exact mappingCocone_iso_of_factor e (cotangentCochainMapOfDerivation φ d) g hfg hAug

end HodgeAtoms.Stack
