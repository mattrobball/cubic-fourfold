module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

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

set_option cleanup.letToHave false in

theorem linearPicardComparisonMatchesDerived.toTie {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (L : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) :
    let O := FlatRing(site)
    let J := FlatTopology(F, site)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let K := (DmStackDualComplex F hF hStk site hX v
      (HodgeAtoms.derivedSheafMonoidalClosedData O)).obj (op L)
    let Krep := (DerivedCategory.Q (C := Modules(O))).objPreimage K
    let trunc := (goodTruncationArrow Modules(O)).obj Krep
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let t := W.mapArrow.obj trunc
    let Q := abelianQuotientStack J t.left t.right t.hom
    let moduleLinear := (moduleQuotient_linearPicard O trunc.hom).choose
    let Pflat := dmStackDualPicard F hF hStk site hX v L
    ∀ (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Pflat)
    (picardModel : PicardStackMorphism Pflat _
      (fun z => linearFlat.monoidal z.as.unop)
      (fun z => moduleLinear.monoidal z.as.unop)
      (fun z => linearFlat.symmetric z.as.unop)
      (fun z => moduleLinear.symmetric z.as.unop)
      (fun f => linearFlat.restrictionMonoidal f)
      (fun f => moduleLinear.restrictionMonoidal f)),
      linearPicardComparisonMatchesDerived F hF hStk site hX v L
        Pflat rfl trunc rfl moduleLinear rfl linearFlat picardModel →
      letI : ∀ U : AsSmall.{1} F.CoGrothendieck,
          HasWeakSheafify (J.over U) (Type 1) := fun U => inferInstance
      letI : ∀ U : AsSmall.{1} F.CoGrothendieck,
          (J.over U).WEqualsLocallyBijective (Type 1) :=
        fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _ _
      DerivedTie O K picardModel.toStrongTrans := by
  intro O J v K Krep trunc W t Q moduleLinear Pflat linearFlat picardModel ht
  exact ht

end HodgeAtoms.Stack
