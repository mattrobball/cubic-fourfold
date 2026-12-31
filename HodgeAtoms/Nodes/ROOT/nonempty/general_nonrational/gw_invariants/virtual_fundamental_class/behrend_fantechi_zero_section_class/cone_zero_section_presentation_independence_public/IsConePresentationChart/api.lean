module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConePresentationChart
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConePresentationChart
import StacksFrontier.AlgebraicGeometry.Spaces.AffineHigherPushforwardVanishing
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafCompletionQuotient

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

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
local notation "baseComparison" => sliceExtensionTotalComparison F ⋙ AsSmall.up

set_option quotPrecheck false in
local notation "dualPicard(" h ", " v ", " E ")" =>
  dmStackDualPicard F hF hStk site h v E

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
/-- If the dual of the negative term of the presentation is zero, every chart
for it has zero carrier module: the chart iso identifies the carrier with the
pullback of that dual. -/
theorem IsConePresentationChart.isZero_carrier_of_isZero_neg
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
    {Y : StackInGroupoids.{0}} {hY : IsDeligneMumford Y}
    (incl : StackInGroupoids.Hom Y (Xₛ).X)
    {r : ℕ} {module : StackFiniteLocallyFreeModule Y}
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y hY r module)
    (toEcal : StackInGroupoids.Hom bundle.total Ecal)
    (hOver : toEcal ≫ cone.p ≅ bundle.proj ≫ incl)
    (hchart : IsConePresentationChart site hX v E Ecal cone model presentation incl bundle toEcal hOver)
    (A0 : SchemeChartEtaleObjectData
      (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension F))
    (hneg : Limits.IsZero presentation.neg.dual) :
    Limits.IsZero module.carrier := by
  obtain ⟨dc, rc, -, hA⟩ := hchart
  obtain ⟨-, -, -, dualSections, -, -, -, -, -, -, -, -, -, -, -⟩ := hA A0
  haveI : (Sheaf.modulePullback Rₑ R𝒻 v).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Rₑ R𝒻 v).choose
  have hpull0 : Limits.IsZero ((Sheaf.modulePullback Rₑ R𝒻 v).obj presentation.neg.dual) :=
    Stacks.Limits.isZero_obj_of_isZero _ hneg
  have hD0 : Limits.IsZero ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
      ((Sheaf.modulePullback Rₑ R𝒻 v).obj presentation.neg.dual)) :=
    Stacks.Limits.isZero_obj_of_isZero _ hpull0
  have hDfun : Limits.IsZero ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
      ((Sheaf.modulePullback Rₑ R𝒻 v).obj presentation.neg.dual)).obj :=
    Stacks.Limits.isZero_obj_of_isZero
      (CategoryTheory.sheafToPresheaf J𝒻 AddCommGrpCat.{1}) hD0
  have hM0 : Limits.IsZero (module.carrier.val.presheaf ⋙
      AddCommGrpCat.uliftFunctor.{1}) := by
    apply Limits.IsZero.of_iso _ dualSections
    rw [Limits.IsZero.iff_id_eq_zero] at hDfun ⊢
    ext U x
    have happ := NatTrans.congr_app hDfun ((((Pseudofunctor.CoGrothendieck.map incl) ⋙ baseComparison).op).obj U)
    simpa using congrArg (fun f => AddCommGrpCat.Hom.hom f x) happ
  rw [Limits.IsZero.iff_id_eq_zero]
  ext U a
  have hpt : Limits.IsZero ((module.carrier.val.presheaf ⋙
      AddCommGrpCat.uliftFunctor.{1}).obj U) := by
    rw [Limits.IsZero.iff_id_eq_zero] at hM0 ⊢
    exact NatTrans.congr_app hM0 _
  have hau : a = 0 :=
    congrArg ULift.down (@Subsingleton.elim _
      (AddCommGrpCat.isZero_iff_subsingleton.mp hpt) (ULift.up a) (ULift.up 0))
  have hz : (ModuleCat.Hom.hom ((SheafOfModules.Hom.val
      (0 : module.carrier ⟶ module.carrier)).app U)) a = 0 := rfl
  simpa [hz] using hau

end

end HodgeAtoms.Stack
