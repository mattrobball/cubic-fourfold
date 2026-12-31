module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_cochain_map_of_derivation
import HodgeAtoms.Nodes.Concepts.split_pair_relative_derivation
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone

public noncomputable section

open CategoryTheory PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Correct the polynomial cotangent complex by the relative differentials
of the first section pulled back along the common retraction. The map to the
correction module is induced by the second section. -/
@[blueprint "cotangent_cochain_with_split_correction"]
def cotangentCochainWithSplitCorrection
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B R : Sheaf J CommRingCat.{w}} (a : A ⟶ B) (i j : B ⟶ R) (r : R ⟶ B)
    (hi : i ≫ r = 𝟙 B) (hj : j ≫ r = 𝟙 B) (ha : a ≫ i = a ≫ j)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))] :
    CochainComplex (SheafOfModules.{w} (ringCatSheaf B)) ℤ := by
  let q : Under.mk i.hom ⟶ Under.mk (𝟙 B.obj) := Under.homMk r.hom
    (congrArg (fun k : B ⟶ B => k.hom) hi)
  let P := Over.mk q
  let N := PresheafCotangent.augmentedModule P
  let ρ := Functor.whiskerRight r.hom (forget₂ CommRingCat RingCat.{w})
  let η := (PresheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
    (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w}) ρ).unit.app
    (DifferentialsConstruction.relativeDifferentials' i.hom)
  let d₀ : Derivation' (N.restrictScalarsObj ρ) i.hom :=
    (DifferentialsConstruction.derivation' i.hom).postcomp η
  let d := splitPairRelativeDerivation a.hom i.hom j.hom r.hom
    (congrArg (fun k : B ⟶ B => k.hom) hj) (congrArg (fun k : A ⟶ R => k.hom) ha) d₀
  let σ := 𝟙 (ringCatSheaf B).obj
  let M : SheafOfModules.{w} (ringCatSheaf B) := (PresheafOfModules.sheafification σ).obj N
  let dM : Derivation' M.val a.hom :=
    d.postcomp ((PresheafOfModules.sheafificationAdjunction σ).unit.app N)
  exact CochainComplex.mappingCocone (cotangentCochainMapOfDerivation a dM)

/-- The projection from the corrected complex to the polynomial cotangent complex. -/
def cotangentCochainWithSplitCorrection.toCotangent
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B R : Sheaf J CommRingCat.{w}} (a : A ⟶ B) (i j : B ⟶ R) (r : R ⟶ B)
    (hi : i ≫ r = 𝟙 B) (hj : j ≫ r = 𝟙 B) (ha : a ≫ i = a ≫ j)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))] :
    cotangentCochainWithSplitCorrection a i j r hi hj ha ⟶
      cotangentCochainComplexOfSheafMap a :=
  CochainComplex.mappingCocone.fst _

end HodgeAtoms.Stack
