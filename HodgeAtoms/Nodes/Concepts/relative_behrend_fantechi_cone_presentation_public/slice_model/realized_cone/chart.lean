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
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.chart_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConePresentationChart.intro.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_chart_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_trivial_torsor_chart

/-!
# The chart of a realized cone

The quotient chart of the ambient stack of a quotient part is the trivial-torsor chart of the dual
presentation, once the ambient stack is identified with the stack of the realized cone.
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

/-- The quotient map of a quotient part, given as a morphism from the total space of the bundle, lies
over `X` and corresponds to the chart of the abelian quotient stack at the universal section. -/
private theorem exists_quotientPart_square {X : StackOver S} {hDM : IsDeligneMumford X.X} {r₁ : ℕ}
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
/-- Let `Φ` be a functor from the quotient stack of the modules `M₀ → M₁` on `X` to the quotient stack
of the dual presentation, over `g`, which carries points of torsors with the values changed by `c₁`.
If the ambient stack of the quotient part is identified over `g` with the stack `Ecal` of the cone,
through `Φ` and the comparison with the dual Picard stack, then the bundle of `M₁` is the
presentation chart. -/
theorem exists_isConePresentationChart {X : StackOver S} {hDM : IsDeligneMumford X.X} {r₁ : ℕ}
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
    (P : GlobalTwoTermPresentation (Xₛ).X hX.1 E)
    (g : StackInGroupoids.Hom X.X (Xₛ).X) (qMap : StackInGroupoids.Hom V₁.total Q.ambient.X)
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
    let baseMap := CoGrothendieck.map g ⋙ baseComparison
    let dual := DmStackDualComplex F hF hStk site hX.1 v (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)
    let d := Arrow.mk (pull.map dualDifferential)
    let forgetComparison := derivedTwoTermRestrictionIso forgetMod 0 (a := d) (Iso.refl _)
    let JX := (CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology
    let forgetX := SheafOfModules.toSheaf
      (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let quotientX := abelianQuotientStack JX (forgetX.obj M₀.carrier) (forgetX.obj M₁.carrier)
      (forgetX.map δ)
    ∀ (realization : DerivedCategory.Q.obj ((cochainDoubleFunctor _ 0).obj d) ≅
        dual.obj (op (DerivedCategory.Q.obj (HomologicalComplex.double
          (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          P.differential (by decide)))))
      (c₁ : M ≅ baseMap.op ⋙ D.obj)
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
                  from c₁.hom.app (op x) (ULift.up m)))
      (comparison : Bicategory.Equivalence quotient (dualPicard(hX.1, v, E)))
      (_ : IsTwoTermDerivedPicardComparison J𝒻 δ' _
        (forgetComparison ≪≫ forgetMod.mapDerivedCategory.mapIso
          (realization ≪≫ dual.mapIso P.iso.symm.op)) comparison.hom)
      (Φ : quotientX.CoGrothendieck ⥤ quotient.CoGrothendieck)
      (β : Φ ⋙ CoGrothendieck.forget quotient ≅ CoGrothendieck.forget quotientX ⋙ baseMap)
      (_ : PreservesQuotientPoints Φ β (fun x b => c₁.hom.app (op x) (ULift.up b)))
      (hModel : model.functor ⋙ CoGrothendieck.forget (dualPicard(hX.1, v, E)) ≅
        CoGrothendieck.map image.p ⋙ baseComparison)
      (t : StackInGroupoids.Hom Q.ambient.X Ecal) (cell : t ≫ image.p ≅ Q.ambientProj ≫ g)
      (τ : CoGrothendieck.map t ⋙ model.functor ≅
        Q.quotientChartEquiv.functor ⋙ Φ ⋙ CoGrothendieck.map comparison.hom)
      (_ : ∀ a, (τ.hom.app a).base ≫ β.hom.app (Q.quotientChartEquiv.functor.obj a) ≫
          baseMap.map (Q.quotientHeQ.hom.app a) =
        hModel.hom.app ((CoGrothendieck.map t).obj a) ≫
          (baseComparison).map (totalModificationComponent cell a).hom),
      ∀ (toEcal : StackInGroupoids.Hom V₁.total Ecal) (_ : toEcal = qMap.vcomp t),
        ∃ hOver : toEcal ≫ image.p ≅ V₁.proj ≫ g,
          IsConePresentationChart site hX v E Ecal image model P g V₁ toEcal hOver := by
  intro pull forgetMod dualDifferential δ' A D source quotient M baseMap dual d forgetComparison JX
    forgetX quotientX realization c₁ hlinear comparison hcomparison Φ β hΦ hModel t cell τ hτ toEcal hto
  subst hto
  obtain ⟨tri, comm, hcomm⟩ := exists_quotientPart_square Q qMap hq
  obtain ⟨χ', ⟨T'⟩⟩ := abelianQuotient_trivialTorsorChart J𝒻 A D δ'
  have hc : ∀ {x y : X.X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y)
      (b : (forgetX.obj M₁.carrier).obj.obj (op y)),
      c₁.hom.app (op x) (ULift.up ((forgetX.obj M₁.carrier).obj.map f.op b)) =
        D.obj.map (baseMap.map f).op (c₁.hom.app (op y) (ULift.up b)) := fun f b =>
    ConcreteCategory.congr_hom (c₁.hom.naturality f.op) (ULift.up b)
  obtain ⟨hOver, s', hSource, square, hval, hsq⟩ := exists_quotient_chart_square
    (c := fun x b => c₁.hom.app (op x) (ULift.up b)) cell tri hc hΦ
    Q.quotientChartMap ⟨Q.quotientTrivialization, Q.quotientRestriction⟩ χ' T'
    Q.quotientChartSections τ comm Q.quotientSectionProjection Q.quotientHeQ
    hcomm hModel hτ (fun y => V₁.universal.1 (op y)) Q.quotientUniversalSection
  exact ⟨hOver, isConePresentationChart_of_data site hX v hv E Ecal image model P g V₁
    _ hOver realization c₁ comparison χ' s' hSource ⟨T'⟩ hcomparison hlinear hval hModel square hsq⟩

end

end HodgeAtoms.Stack
