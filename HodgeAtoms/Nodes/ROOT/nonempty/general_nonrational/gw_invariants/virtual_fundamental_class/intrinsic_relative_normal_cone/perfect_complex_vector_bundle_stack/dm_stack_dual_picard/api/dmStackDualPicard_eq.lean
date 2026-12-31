module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_derived_complex.api

public section

universe w v u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

namespace HodgeAtoms

/-- The derived-dual Picard stack is the Picard stack of the derived dual
complex forgotten to additive sheaves. -/
theorem dmStackDualPicard_eq
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (EtaleRing(F, hF, hStk)) (FlatRing(site)))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) :
    dmStackDualPicard F hF hStk site hDM v E =
      picardStackOfDerivedComplex FlatTopology(F, site)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).mapDerivedCategory.obj
          ((DmStackDualComplex F hF hStk site hDM v
            (derivedSheafMonoidalClosedData FlatRing(site))).obj (op E))) := by
  unfold dmStackDualPicard
  rfl

/-- The derived-dual Picard stack is the quotient Picard diagram of the good
truncation of the chosen representative of its big flat derived dual, forgotten
from modules to additive sheaves. -/
theorem dmStackDualPicard_eq_diagram
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (EtaleRing(F, hF, hStk)) (FlatRing(site)))
    [∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1)]
    [∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1)]
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) :
    dmStackDualPicard F hF hStk site hDM v E =
      (derivedPicardDiagram FlatTopology(F, site)
        ((DerivedCategory.Q (C := Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).objPreimage
          ((SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapDerivedCategory.obj
            ((DmStackDualComplex F hF hStk site hDM v
              (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E))))).diagram :=
  (dmStackDualPicard_eq F hF hStk site hDM v E).trans
    (picardStackOfDerivedComplex_eq_diagram _ _)

end HodgeAtoms
