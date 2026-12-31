module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConePresentationChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_two_term_restriction_iso
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivial_torsor_chart_data
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConePresentationChart
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical

/-!
# How to give the chart of a presented cone

The data which make a bundle over a stack the restriction of the trivial-torsor chart of the dual
presentation, for a morphism of ringed topoi which is canonical on scheme charts.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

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
/-- A realization of the derived dual by the dual presentation, an identification of the sections of
the dual term, a comparison of the quotient stack with the dual Picard stack, the trivial-torsor chart
and a square over the base make the bundle a presentation chart, when the morphism of ringed topoi is
canonical on scheme charts. -/
theorem isConePresentationChart_of_data
    [GrothendieckTopology.HasSheafCompose J𝒻 (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J𝒻 AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻 AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻))]
    [HasDerivedCategory.{1} (Sheaf J𝒻 AddCommGrpCat.{1})]
    (hX : IsDeligneMumford (Xₛ).X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Xₛ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Xₛ)
    [HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (Xₛ).X.toSchPseudofunctor)))]
    (v : Sheaf.RingedToposMorphism Rₑ R𝒻)
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hX.1 v)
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
    (hOver : toEcal ≫ cone.p ≅ bundle.proj ≫ incl) :
    let pull := Sheaf.modulePullback Rₑ R𝒻 v
    let forgetMod := SheafOfModules.toSheaf (ringCatSheaf R𝒻)
    let dualDifferential := (pre presentation.differential).app (SheafOfModules.unit (ringCatSheaf Rₑ))
    let δ := forgetMod.map (pull.map dualDifferential)
    let A := forgetMod.obj (pull.obj presentation.zero.dual)
    let D := forgetMod.obj (pull.obj presentation.neg.dual)
    let source := ((CategoryTheory.Pseudofunctor.ofPresheaf (D.obj ⋙ forget AddCommGrpCat)).comp
      (catObjectULift.{1})).comp (catULift.{1})
    let quotient := abelianQuotientStack J𝒻 A D δ
    let M := module.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1}
    let baseMap := CoGrothendieck.map incl ⋙ baseComparison
    let bundleMap := CoGrothendieck.map bundle.proj
    let dual := DmStackDualComplex F hF hStk site hX.1 v (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)
    let d := Arrow.mk (pull.map dualDifferential)
    let forgetComparison := derivedTwoTermRestrictionIso forgetMod 0 (a := d) (Iso.refl _)
    ∀ (realization : DerivedCategory.Q.obj ((cochainDoubleFunctor _ 0).obj d) ≅
        dual.obj (op (DerivedCategory.Q.obj (HomologicalComplex.double
          (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          presentation.differential (by decide)))))
      (dualSections : M ≅ baseMap.op ⋙ D.obj)
      (comparison : Bicategory.Equivalence quotient (dualPicard(hX.1, v, E)))
      (chart : source ⟶ quotient)
      (s : bundle.total.toSchPseudofunctor.CoGrothendieck ⥤ source.CoGrothendieck)
      (hSource : s ⋙ CoGrothendieck.forget source =
        CoGrothendieck.map (bundle.proj ≫ incl) ⋙ baseComparison)
      (htriv : Nonempty (TrivialTorsorChartData J𝒻 A D δ chart))
      (hcomparison : IsTwoTermDerivedPicardComparison J𝒻 δ _
        (forgetComparison ≪≫ forgetMod.mapDerivedCategory.mapIso
          (realization ≪≫ dual.mapIso presentation.iso.symm.op)) comparison.hom)
      (hlinear : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck),
        ∃ h : (R𝒻).obj.obj (op (baseMap.obj x)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))),
          ∀ (a : (ringCatSheaf
              (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj (op x))
            (m : module.carrier.val.obj (op x)),
            dualSections.hom.app (op x) (ULift.up (a • m)) =
              (show (ringCatSheaf R𝒻).obj.obj (op (baseMap.obj x)) from
                eqToHom h.symm (ULift.up a)) •
                (show (pull.obj presentation.neg.dual).val.obj (op (baseMap.obj x))
                  from dualSections.hom.app (op x) (ULift.up m)))
      (huniversal : ∀ y,
        let b : ULift.{1} ((CategoryTheory.Pseudofunctor.ofPresheaf (D.obj ⋙ forget AddCommGrpCat)).obj
          ⟨op (s.obj y).base⟩) := (s.obj y).fiber
        HEq (pt (D.obj ⋙ forget AddCommGrpCat) b.down)
          (dualSections.hom.app (op (bundleMap.obj y))
            (ULift.up (bundle.universal.1 (op y)))))
      (hModel : model.functor ⋙ CoGrothendieck.forget (dualPicard(hX.1, v, E)) ≅
            CoGrothendieck.map cone.p ⋙ baseComparison)
      (square : CoGrothendieck.map toEcal ⋙ model.functor ≅
            s ⋙ CoGrothendieck.map chart ⋙ CoGrothendieck.map comparison.hom)
      (hsquare : ∀ y, (square.hom.app y).base ≫ eqToHom (Functor.congr_obj hSource y) =
          hModel.hom.app ((CoGrothendieck.map toEcal).obj y) ≫
            (baseComparison).map (totalModificationComponent hOver y).hom),
      IsConePresentationChart site hX v E Ecal cone model presentation incl bundle toEcal hOver := by
  intro pull forgetMod dualDifferential δ A D source quotient M baseMap bundleMap dual d
    forgetComparison realization dualSections comparison chart s hSource htriv hcomparison hlinear
    huniversal hModel square hsquare
  obtain ⟨dc, rc, h1, h2⟩ := hv
  exact ⟨dc, rc, h1, fun A0 => ⟨(h2 A0).1, (h2 A0).2, realization, dualSections, comparison, chart, s,
    hSource, htriv, hcomparison, hlinear, huniversal, hModel, square, hsquare⟩⟩

end

end HodgeAtoms.Stack
