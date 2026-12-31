module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_two_term_restriction_iso
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data_public.ChartSliceData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivial_torsor_chart_data
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.stack_chow_group.api
import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.CategoryTheory.Sites.ComparableTopologies

namespace HodgeAtoms.Stack

open TauCeti.AlgebraicGeometry

universe u


end HodgeAtoms.Stack

public noncomputable section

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
local notation "baseComparison" => sliceExtensionTotalComparison F ⋙ AsSmall.up

set_option quotPrecheck false in
local notation "dualPicard(" h ", " v ", " E ")" =>
  dmStackDualPicard F hF hStk site h v E



attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
/-- The bundle over `Y` and its map realize the restriction along `incl` of the
trivial-torsor chart of the dual presentation. Its ringed-topos morphism is a
morphism admitting the big-flat-to-small-etale comparison data. Its derived-dual
isomorphism is quantified existentially, so the predicate does not depend on an
arbitrary witness chosen from an existence statement. -/
def IsConePresentationChart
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
    (hOver : toEcal ≫ cone.p ≅ bundle.proj ≫ incl) : Prop :=
    let X := HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let Rfl := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    ∃ (dc : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (rc : Sheaf.ringedDirectImage v.geometric ⋙ sheafToPresheaf J CommRingCat.{1} ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K CommRingCat.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj q.op),
      let β := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v.geometric).homEquiv
        R Rfl v.structureMap
      let η := (sheafificationAdjunction J CommRingCat.{1}).unit.app (structurePresheaf X)
      (∀ (A : SchemeChartEtaleObjectData X),
        ∃ hΓ : Rfl.obj.obj (op (q.obj A)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))),
          ∀ s : globalFunctions A.object.V.obj,
            (eqToHom hΓ)
              ((rc.hom.app Rfl).app (op A) (β.hom.app (op A.object) (η.app (op A.object) s))) =
            ULift.up (s.1 (Functor.elementsMk A.object.V.obj (op A.U)
              (A.chart.inv.hom.app (op A.U) (𝟙 A.U))))) ∧
      ∀ (A : SchemeChartEtaleObjectData X),
        let chartMap := geometricChartComparison (J := J) (K := K) p q v.geometric dc A
        IsIso chartMap ∧ Nonempty (ChartSliceData (J := J) (K := K) R Rfl v (p.obj A) (q.obj A) chartMap) ∧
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
    ∃ (realization : DerivedCategory.Q.obj ((cochainDoubleFunctor _ 0).obj d) ≅
        dual.obj (op (DerivedCategory.Q.obj (HomologicalComplex.double
          (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          presentation.differential (by decide))))) ,
    ∃ (dualSections : M ≅ baseMap.op ⋙ D.obj)
      (comparison : Bicategory.Equivalence quotient (dualPicard(hX.1, v, E)))
      (chart : source ⟶ quotient)
      (s : bundle.total.toSchPseudofunctor.CoGrothendieck ⥤ source.CoGrothendieck)
      (hSource : s ⋙ CoGrothendieck.forget source =
        CoGrothendieck.map (bundle.proj ≫ incl) ⋙ baseComparison),
      Nonempty (TrivialTorsorChartData J𝒻 A D δ chart) ∧
      IsTwoTermDerivedPicardComparison J𝒻 δ _
        (forgetComparison ≪≫ forgetMod.mapDerivedCategory.mapIso
          (realization ≪≫ dual.mapIso presentation.iso.symm.op)) comparison.hom ∧
      (∀ (x : Y.toSchPseudofunctor.CoGrothendieck),
        ∃ h : (R𝒻).obj.obj (op (baseMap.obj x)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))),
          ∀ (a : (ringCatSheaf
              (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj (op x))
            (m : module.carrier.val.obj (op x)),
            dualSections.hom.app (op x) (ULift.up (a • m)) =
              (show (ringCatSheaf R𝒻).obj.obj (op (baseMap.obj x)) from
                eqToHom h.symm (ULift.up a)) •
                (show (pull.obj presentation.neg.dual).val.obj (op (baseMap.obj x))
                  from dualSections.hom.app (op x) (ULift.up m))) ∧
      (∀ y,
        let b : ULift.{1} ((CategoryTheory.Pseudofunctor.ofPresheaf (D.obj ⋙ forget AddCommGrpCat)).obj
          ⟨op (s.obj y).base⟩) := (s.obj y).fiber
        HEq (pt (D.obj ⋙ forget AddCommGrpCat) b.down)
          (dualSections.hom.app (op (bundleMap.obj y))
            (ULift.up (bundle.universal.1 (op y))))) ∧
      ∃ (hModel : model.functor ⋙ CoGrothendieck.forget (dualPicard(hX.1, v, E)) ≅
            CoGrothendieck.map cone.p ⋙ baseComparison)
        (square : CoGrothendieck.map toEcal ⋙ model.functor ≅
            s ⋙ CoGrothendieck.map chart ⋙ CoGrothendieck.map comparison.hom),
        ∀ y, (square.hom.app y).base ≫ eqToHom (Functor.congr_obj hSource y) =
          hModel.hom.app ((CoGrothendieck.map toEcal).obj y) ≫
            (baseComparison).map (totalModificationComponent hOver y).hom


end



section





end

end HodgeAtoms.Stack
