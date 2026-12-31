module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.obstructionConeEmbeddingData
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentAux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import Mathlib.Analysis.Complex.Basic

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- At the canonical truncation a matching comparison satisfies the derived tie. -/
theorem derivedTie_of_linearPicardComparison
    {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (B : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (LB : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) B))
    (M : PicardStackMorphism _ _
      (fun z => LB.monoidal z.as.unop) (fun z => ((@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U)) _ _ ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op B)))).hom).choose).monoidal z.as.unop)
      (fun z => LB.symmetric z.as.unop) (fun z => ((@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U)) _ _ ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op B)))).hom).choose).symmetric z.as.unop)
      (fun f => LB.restrictionMonoidal f) (fun f => ((@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U)) _ _ ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op B)))).hom).choose).restrictionMonoidal f))
    (h : linearPicardComparisonMatchesDerived F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) B
      (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) B) rfl
      ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op B)))) rfl
      ((@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U)) _ _ ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op B)))).hom).choose) rfl LB M) :
    letI : ∀ U : AsSmall.{1} F.CoGrothendieck,
        HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1) := fun U => inferInstance
    letI : ∀ U : AsSmall.{1} F.CoGrothendieck,
        ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1) :=
      fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _ _
    DerivedTie FlatRing(site) ((DmStackDualComplex F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj (op B))
      M.toStrongTrans := by
  exact h

end HodgeAtoms.Stack
