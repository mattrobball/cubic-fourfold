module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalChartPicardTests
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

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


open Pseudofunctor.CoGrothendieck (map)
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem normalModulePresentationAt_of_sections {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [locAdd : HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (shared : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (Krep : CochainComplex Modules(FlatRing(site)) ℤ) {D : Type 2} (x : D) :
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let O := FlatRing(site)
    let J := FlatTopology(F, site)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let Fl := SheafOfModules.{1} (ringCatSheaf O)
    let trunc := (goodTruncationArrow Fl).obj Krep
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let t := W.mapArrow.obj trunc
    let Q := abelianQuotientStack J t.left t.right t.hom
    let M := (moduleQuotient_linearPicard O trunc.hom).choose
    let e := cotangentBigFlatSiteEquivalence F
    let E := sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse
    let P := e.functor.op.toPseudofunctor.comp Q
    let L := (linearPicard_siteEquivalence e
      (cotangentBigFlatSiteEquivalence_inducedTopology F site)
      ⟨_, cotangentBigFlatSiteEquivalence_isSheaf F⟩ O
      (cotangentBigFlatSiteEquivalence_ringIso F site) Q M).choose
    let act := shared.action
    let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
    (∀ R : (shared.normal.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck) → Prop, (∀ m : (shared.normal.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck), HEq m x → R m) → NormalSectionData act L E R) →
    (∀ c, NormalChartPicardTests F hF hStk site S hS p a hX A shared Krep x c) →
    NormalModulePresentationAt F hF hStk site S hS p a hX A shared Krep := by
  refine fun hs hc => ⟨hs _ ?_⟩
  refine fun m hm g g' d hg hg' c => ?_
  exact (hc c).realizes (_locAdd := locAdd) m hm g g' d hg hg'

end HodgeAtoms.Stack
