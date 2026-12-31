module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConeFibreProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConePresentationChart
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.Topology.Sheaves.Cohomology.Instances

namespace HodgeAtoms.Stack

open TauCeti.AlgebraicGeometry

universe u


end HodgeAtoms.Stack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "B" => Spec (CommRingCat.of ℂ)




open Opposite MonoidalClosed Pseudofunctor.CoGrothendieck
attribute [local instance] CategoryTheory.uliftCategory

section
variable {S : Scheme.{0}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {hStk : F.IsStack (Scheme.fppfTopology.over S)}
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

local notation "Xₛ" => StackOver.ofSlice F hF hStk
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (Xₛ).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => site.structureSheafAsSmall.{0, 1, 1}
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology

set_option quotPrecheck false in
local notation "dualPicard(" h ", " v ", " E ")" =>
  dmStackDualPicard F hF hStk site h v E




/-- A canonical quotient chart and its Gysin data over a constant-rank piece of the base. -/
structure ConePresentationPackage
    [GrothendieckTopology.HasSheafCompose J𝒻 (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J𝒻 AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻 AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻))]
    [HasDerivedCategory.{1} (Sheaf J𝒻 AddCommGrpCat.{1})]
    (hX : IsDeligneMumford (Xₛ).X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Xₛ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Xₛ)
    [HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (Xₛ).X.toSchPseudofunctor)))]
    (v : Sheaf.RingedToposMorphism Rₑ R𝒻)
    (E : DerivedCategory
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (Xₛ).X.toSchPseudofunctor))))
    (Ecal : StackInGroupoids.{0})
    (cone : PresentationCompatibleClosedSubconeStack Xₛ Ecal)
    (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ (dualPicard(hX.1, v, E)).CoGrothendieck)
    (presentation : GlobalTwoTermPresentation (Xₛ).X hX.1 E)
    (Y : StackOver S) (hY : IsSeparatedDMFiniteType Y) (incl : StackOver.Hom Y Xₛ) where
  r : ℕ
  module : StackFiniteLocallyFreeModule Y.X
  bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 r module
  hV : IsSeparatedDMFiniteType ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩
  hf : IsFlatMorphismDMStacks bundle.proj
  hr : IsPureRelativeDimensionDMStacks bundle.proj r
  toEcal : StackInGroupoids.Hom bundle.total Ecal
  CG : ClosedSubstack bundle.total
  hFibre : IsConeFibreProduct cone toEcal CG
  hOver : toEcal ≫ cone.p ≅ bundle.proj ≫ incl.left
  hZero :
    (show Y.X.toSchPseudofunctor ⟶ Ecal.toSchPseudofunctor from
      bundle.zero.vcomp toEcal) ≅ incl.left.vcomp cone.contractionAction.zeroSection
  hSmooth : IsRepresentableWith (HoldsViaSome @Smooth) toEcal
  hSurj :
    IsRepresentableWith (HoldsViaSome @Surjective)
      (twoFibreProductLift cone.p incl.left toEcal bundle.proj hOver)
  chartModel :
    IsConePresentationChart site hX v E Ecal cone model presentation incl.left bundle toEcal hOver

end



section





end

end HodgeAtoms.Stack
