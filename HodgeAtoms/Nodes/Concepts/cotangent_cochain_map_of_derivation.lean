module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal

public noncomputable section

open CategoryTheory PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- A relative derivation induces a map from the polynomial cotangent complex to
its coefficient module in degree zero. -/
@[blueprint "cotangent_cochain_map_of_derivation"]
def cotangentCochainMapOfDerivation
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    {M : SheafOfModules.{w} (ringCatSheaf B)} (d : Derivation' M.val φ.hom) :
    cotangentCochainComplexOfSheafMap φ ⟶ (CochainComplex.singleFunctor _ 0).obj M :=
  let m := ((sheafDifferentialPair_universal φ M).2 d).choose
  (cotangentDegreeZeroAugmentation_existsUnique φ).choose ≫
    (CochainComplex.singleFunctor _ 0).map m

end HodgeAtoms.Stack
