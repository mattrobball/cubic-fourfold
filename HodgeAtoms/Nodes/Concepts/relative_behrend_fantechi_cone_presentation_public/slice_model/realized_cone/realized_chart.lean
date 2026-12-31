module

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
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.chart
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.ambient_total
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_transport_iso
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.comparison_exists.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConePresentationChart.general.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv

/-!
# The realized chart of a quotient part

The ambient stack of a quotient part is equivalent to the stack of the cone of a slice model, and
the quotient map followed by this equivalence is the presentation chart of the cone.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

open Opposite MonoidalClosed Pseudofunctor.CoGrothendieck
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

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
/-- Let the maps of modules `M₀ → M₁` on `X` and of the duals of the terms of a two-term presentation
on a slice model of `X` have the same sections on test schemes. Then the ambient stack of a quotient
part of `M₀ → M₁` is equivalent, over the slice model, to the stack of every cone on it whose total
category is the dual Picard stack, and the quotient map followed by the equivalence is the
presentation chart. -/
theorem exists_realized_chart {X : StackOver S} {hDM : IsDeligneMumford X.X} {r₁ : ℕ}
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier}
    {V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hDM r₁ M₁}
    (Q : BehrendFantechiQuotientPart X hDM M₀ M₁ δ V₁)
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
    (image : PresentationCompatibleClosedSubconeStack Xₛ Ecal)
    (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ (dualPicard(hX.1, v, E)).CoGrothendieck)
    (hModel : model.functor ⋙ CoGrothendieck.forget (dualPicard(hX.1, v, E)) ⋙ AsSmall.down ≅
      CoGrothendieck.map image.p ⋙ sliceExtensionTotalComparison F)
    (P : GlobalTwoTermPresentation (Xₛ).X hX.1 E)
    (e : Bicategory.Equivalence (Xₛ).X.toSchPseudofunctor X.X.toSchPseudofunctor)
    (qMap : StackInGroupoids.Hom V₁.total Q.ambient.X)
    (hq : qMap = (Q.bundleEq ▸ Q.quotient).left) :
    let pull := Sheaf.modulePullback Rₑ R𝒻 v
    let forgetMod := SheafOfModules.toSheaf (ringCatSheaf R𝒻)
    let dualDifferential := (pre P.differential).app (SheafOfModules.unit (ringCatSheaf Rₑ))
    let δ' := forgetMod.map (pull.map dualDifferential)
    let A := forgetMod.obj (pull.obj P.zero.dual)
    let D := forgetMod.obj (pull.obj P.neg.dual)
    let source := ((CategoryTheory.Pseudofunctor.ofPresheaf (D.obj ⋙ forget AddCommGrpCat)).comp
      (catObjectULift.{1})).comp (catULift.{1})
    let quotient := abelianQuotientStack J𝒻 A D δ'
    let M := M₁.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1}
    let baseMap := CoGrothendieck.map e.inv ⋙ baseComparison
    let dual := DmStackDualComplex F hF hStk site hX.1 v (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)
    let d := Arrow.mk (pull.map dualDifferential)
    let forgetComparison := derivedTwoTermRestrictionIso forgetMod 0 (a := d) (Iso.refl _)
    let JX := (CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology
    let forgetX := SheafOfModules.toSheaf
      (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let quotientX := abelianQuotientStack JX (forgetX.obj M₀.carrier) (forgetX.obj M₁.carrier)
      (forgetX.map δ)
    let M' := M₀.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1}
    ∀ (c₀ : M' ≅ baseMap.op ⋙ A.obj) (c₁ : M ≅ baseMap.op ⋙ D.obj)
      (_ : Functor.whiskerRight (forgetX.map δ).hom AddCommGrpCat.uliftFunctor.{1} ≫ c₁.hom =
        c₀.hom ≫ Functor.whiskerLeft baseMap.op δ'.hom)
      (hlinear : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck),
        ∃ h : (R𝒻).obj.obj (op (baseMap.obj x)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))),
          ∀ (a : (ringCatSheaf
              (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid)).obj.obj (op x))
            (m : M₁.carrier.val.obj (op x)),
            c₁.hom.app (op x) (ULift.up (a • m)) =
              (show (ringCatSheaf R𝒻).obj.obj (op (baseMap.obj x)) from
                eqToHom h.symm (ULift.up a)) •
                (show (pull.obj P.neg.dual).val.obj (op (baseMap.obj x))
                  from c₁.hom.app (op x) (ULift.up m))),
      ∃ (w : Bicategory.Equivalence Q.ambient.X.toSchPseudofunctor Ecal.toSchPseudofunctor)
        (_ : w.hom ≫ image.p ≅ Q.ambientProj ≫ e.inv)
        (toEcal : StackInGroupoids.Hom V₁.total Ecal) (_ : toEcal = qMap.vcomp w.hom)
        (hOver : toEcal ≫ image.p ≅ V₁.proj ≫ e.inv),
        IsConePresentationChart site hX v E Ecal image model P e.inv V₁ toEcal hOver := by
  intro pull forgetMod dualDifferential δ' A D source quotient M baseMap dual d forgetComparison JX
    forgetX quotientX M' c₀ c₁ hd hlinear
  have hinv : (CoGrothendieck.map e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence e.inv fun a => e.symm.isEquivalence_hom_app a
  have hH : baseMap.IsEquivalence := pointsToBigFlat_isEquivalence F e.inv hinv
  have hJ : baseMap.IsDenseSubsite JX J𝒻 := pointsToBigFlat_isDenseSubsite F hF site e.inv hinv
  obtain ⟨Φ, β, hΦ, hpts⟩ := exists_quotient_total_equivalence_of_iso
    (J := JX) (J' := J𝒻) (d := forgetX.map δ) (d' := δ') baseMap c₀ c₁ hd
  obtain ⟨realization⟩ := exists_derivedDual_realization site hX.1 v E P
  obtain ⟨comparison, hcomparison⟩ := exists_isTwoTermDerivedPicardComparison J𝒻 δ' _
    (forgetComparison ≪≫ forgetMod.mapDerivedCategory.mapIso
      (realization ≪≫ dual.mapIso P.iso.symm.op))
  have hbc : (baseComparison).IsEquivalence :=
    sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  let hModel' : model.functor ⋙ CoGrothendieck.forget (dualPicard(hX.1, v, E)) ≅
      CoGrothendieck.map image.p ⋙ baseComparison :=
    Functor.isoWhiskerRight hModel AsSmall.up
  obtain ⟨w, cell, τ, hτ⟩ := exists_ambient_equivalence_of_total Q.ambientProj e.inv image.p
    (Functor.FullyFaithful.ofFullyFaithful baseComparison) Q.quotientChartEquiv Q.quotientHeQ
    Φ hΦ β comparison model hModel'
  obtain ⟨hOver, hchart⟩ := exists_isConePresentationChart.{0} site Q hX v hv E Ecal image model P e.inv
    qMap hq realization c₁ hlinear comparison hcomparison Φ β hpts hModel' w.hom cell τ hτ _ rfl
  exact ⟨w, cell, _, rfl, hOver, hchart⟩

end

end HodgeAtoms.Stack
