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
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_chart_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_trivial_torsor_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConePresentationChart.intro.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.realized_chart
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.ambient_total
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_transport_iso
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.comparison_exists.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConePresentationChart.general.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.chart_square
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_chart_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_trivial_torsor_chart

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
/-- The quotient map of a quotient part, given as a morphism from the total space of the bundle,
lies over `X` and corresponds to the chart of the abelian quotient stack at the universal section. -/
theorem exists_quotientPart_square {X : StackOver S} {hDM : IsDeligneMumford X.X} {r₁ : ℕ}
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier}
    {V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hDM r₁ M₁}
    (Q : BehrendFantechiQuotientPart X hDM M₀ M₁ δ V₁)
    (qMap : StackInGroupoids.Hom V₁.total Q.ambient.X)
    (hq : qMap = (Q.bundleEq ▸ Q.quotient).left) :
    ∃ (tri : (qMap ≫ Q.ambientProj : V₁.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ V₁.proj)
      (comm : CoGrothendieck.map qMap ⋙ Q.quotientChartEquiv.functor ≅
        Q.quotientChartSections ⋙ CoGrothendieck.map Q.quotientChartMap),
      ∀ y, (CoGrothendieck.forget _).map (comm.hom.app y) ≫
          eqToHom (Functor.congr_obj Q.quotientSectionProjection y) =
        Q.quotientHeQ.hom.app ((CoGrothendieck.map qMap).obj y) ≫
          (totalModificationComponent tri y).hom := by
  subst hq
  exact ⟨Q.quotientTriangle, Q.quotientCommutation, Q.quotientCommutationLaw⟩

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
/-- The realized chart of a quotient part with the derived-dual realization fixed in advance:
the data behind the presentation chart are returned together with the presentation chart. -/
theorem exists_realized_chart_of_realization {X : StackOver S} {hDM : IsDeligneMumford X.X} {r₁ : ℕ}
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
    (realization : DerivedCategory.Q.obj ((cochainDoubleFunctor _ 0).obj d) ≅
      dual.obj (op (DerivedCategory.Q.obj (HomologicalComplex.double
        (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
        P.differential (by decide))))) →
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
        IsConePresentationChart site hX v E Ecal image model P e.inv V₁ toEcal hOver ∧
        ∃ (comparison : Bicategory.Equivalence quotient (dualPicard(hX.1, v, E)))
          (chart : source ⟶ quotient)
          (s : V₁.total.toSchPseudofunctor.CoGrothendieck ⥤ source.CoGrothendieck)
          (hSource : s ⋙ CoGrothendieck.forget source =
            CoGrothendieck.map (V₁.proj ≫ e.inv) ⋙ baseComparison),
          Nonempty (TrivialTorsorChartData J𝒻 A D δ' chart) ∧
          IsTwoTermDerivedPicardComparison J𝒻 δ' _
            (forgetComparison ≪≫ forgetMod.mapDerivedCategory.mapIso
              (realization ≪≫ dual.mapIso P.iso.symm.op)) comparison.hom ∧
          (∀ y,
            let b : ULift.{1} ((CategoryTheory.Pseudofunctor.ofPresheaf
              (D.obj ⋙ forget AddCommGrpCat)).obj ⟨op (s.obj y).base⟩) := (s.obj y).fiber
            HEq (pt (D.obj ⋙ forget AddCommGrpCat) b.down)
              (c₁.hom.app (op ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y))
                (ULift.up (V₁.universal.1 (op y))))) ∧
          ∃ (hModel' : model.functor ⋙ CoGrothendieck.forget (dualPicard(hX.1, v, E)) ≅
                CoGrothendieck.map image.p ⋙ baseComparison)
            (square : CoGrothendieck.map toEcal ⋙ model.functor ≅
                s ⋙ CoGrothendieck.map chart ⋙
                  CoGrothendieck.map comparison.hom),
            ∀ y, (square.hom.app y).base ≫ eqToHom (Functor.congr_obj hSource y) =
              hModel'.hom.app ((CoGrothendieck.map toEcal).obj y) ≫
                (baseComparison).map (totalModificationComponent hOver y).hom := by
  intro pull forgetMod dualDifferential δ' A D source quotient M baseMap dual d forgetComparison
    JX forgetX quotientX M' realization c₀ c₁ hd hlinear
  have hinv : (CoGrothendieck.map e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence e.inv fun a => e.symm.isEquivalence_hom_app a
  have hH : baseMap.IsEquivalence := pointsToBigFlat_isEquivalence F e.inv hinv
  have hJ : baseMap.IsDenseSubsite JX J𝒻 := pointsToBigFlat_isDenseSubsite F hF site e.inv hinv
  obtain ⟨Φ, β, hΦ, hpts⟩ := exists_quotient_total_equivalence_of_iso
    (J := JX) (J' := J𝒻) (d := forgetX.map δ) (d' := δ') baseMap c₀ c₁ hd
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
  -- the quotient-chart square and the chart data, as in exists_isConePresentationChart
  obtain ⟨tri, comm, hcomm⟩ := exists_quotientPart_square Q qMap hq
  obtain ⟨χ', ⟨T'⟩⟩ := abelianQuotient_trivialTorsorChart J𝒻 A D δ'
  have hc : ∀ {x y : X.X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y)
      (b : (forgetX.obj M₁.carrier).obj.obj (op y)),
      c₁.hom.app (op x) (ULift.up ((forgetX.obj M₁.carrier).obj.map f.op b)) =
        D.obj.map (baseMap.map f).op (c₁.hom.app (op y) (ULift.up b)) := fun f b =>
    ConcreteCategory.congr_hom (c₁.hom.naturality f.op) (ULift.up b)
  obtain ⟨hOver, s', hSource, square, hval, hsq⟩ := exists_quotient_chart_square
    (c := fun x b => c₁.hom.app (op x) (ULift.up b)) cell tri hc hpts
    Q.quotientChartMap ⟨Q.quotientTrivialization, Q.quotientRestriction⟩ χ' T'
    Q.quotientChartSections τ comm Q.quotientSectionProjection Q.quotientHeQ
    hcomm hModel' hτ (fun y => V₁.universal.1 (op y)) Q.quotientUniversalSection
  refine ⟨w, ?_⟩
  refine ⟨cell, ?_⟩
  refine ⟨qMap.vcomp w.hom, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨hOver, ?_, ?_⟩
  · exact isConePresentationChart_of_data site hX v hv E Ecal image model P e.inv V₁
      (qMap.vcomp w.hom) hOver realization c₁ comparison χ' s'
      hSource ⟨T'⟩ hcomparison hlinear hval hModel' square hsq
  · refine ⟨comparison, ?_⟩
    refine ⟨χ', ?_⟩
    refine ⟨s', ?_⟩
    refine ⟨hSource, ?_⟩
    refine ⟨⟨T'⟩, ?_⟩
    refine ⟨hcomparison, ?_⟩
    exact ⟨hval, hModel', square, hsq⟩
end

end HodgeAtoms.Stack

