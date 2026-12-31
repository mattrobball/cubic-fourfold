module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api.dmStackDualPicard_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_complex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_derived_complex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Scheme

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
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

/-- The big fppf derived-dual Picard stack `dmStackDualPicard F hF hStk site hDM v E` is
the abelian quotient stack of the good truncation of any cochain representative of the
big fppf derived dual of `E`. -/
theorem dmStackDualPicard_eq_abelianQuotientStack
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
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (Krep : CochainComplex (Sheaf FlatTopology(F, site) AddCommGrpCat.{1}) ℤ)
    (hKrep : Krep = cast (by congr 1)
      ((DerivedCategory.Q (C := Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).objPreimage
        ((SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapDerivedCategory.obj
          ((DmStackDualComplex F hF hStk site hDM v
            (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E))))) :
    dmStackDualPicard F hF hStk site hDM v E =
      abelianQuotientStack (FlatTopology(F, site))
        (((goodTruncationArrow (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj Krep).left)
        (((goodTruncationArrow (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj Krep).right)
        (((goodTruncationArrow (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj Krep).hom) := by
  subst Krep
  rw [dmStackDualPicard_eq]
  unfold Stack.picardStackOfDerivedComplex Stack.picardStackOfComplex
  congr 1

end HodgeAtoms
