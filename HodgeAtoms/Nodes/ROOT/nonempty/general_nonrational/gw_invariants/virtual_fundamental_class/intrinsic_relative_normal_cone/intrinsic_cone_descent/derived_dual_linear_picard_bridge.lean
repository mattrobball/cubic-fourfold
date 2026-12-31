module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.multiplicative_scalar_restriction_section
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api.dmStackDualPicard_eq
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_extension_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.slice_chain_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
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

set_option cleanup.letToHave false in
/-- The linear Picard comparison of the derived-dual Picard stack `Pflat` with the
module-quotient stack is the actual derived comparison: on top of the fibrewise
monoidal equivalence and its scalar compatibility, there is scalar Picard extension
data `E` for the good truncation of the cochain representative of the derived
dual, a localized representative isomorphism, an equivalence `c` from the
reindexed extension diagram to the good-truncation quotient diagram, and a
comparison map `d` induced by a derived Picard assignment along the localized
isomorphism, such that composing `c` followed by `d` with the underlying strong
transformation of `picardModel` is isomorphic to the underlying strong
transformation of `E.comparison` (the from-truncation comparison to the module
quotient). Thus `picardModel` has the inverse orientation of `c` followed by
`d` followed by the from-truncation comparison. Moreover `c` is not arbitrary:
up to invertible monoidal modification it is the comparison of `E` at the
representative followed by the additive quotient pushforward along the hom
component of the canonical good-truncation comparison isomorphism for the
forgetful functor at the representative. -/
def linearPicardComparisonMatchesDerived {Base : Scheme.{0}}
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
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (L : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (Pflat : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (hPflat : Pflat = dmStackDualPicard F hF hStk site hX v L)
    (trunc : Arrow Modules(FlatRing(site)))
    (hTrunc : trunc = (goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX v
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj (op L))))
    (moduleLinear : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site)
      (abelianQuotientStack FlatTopology(F, site)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.left)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.right)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).map trunc.hom)))
    (_hMod : moduleLinear = (@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U))
      _ _ trunc.hom).choose)
    (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Pflat)
    (picardModel : PicardStackMorphism Pflat _
      (fun z => linearFlat.monoidal z.as.unop)
      (fun z => moduleLinear.monoidal z.as.unop)
      (fun z => linearFlat.symmetric z.as.unop)
      (fun z => moduleLinear.symmetric z.as.unop)
      (fun f => linearFlat.restrictionMonoidal f)
      (fun f => moduleLinear.restrictionMonoidal f)) : Prop := by
  subst hPflat
  subst hTrunc
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1) := fun U => inferInstance
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1) :=
    fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _ _
  exact DerivedTie FlatRing(site) ((DmStackDualComplex F hF hStk site hX v
    (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj (op L))
    picardModel.toStrongTrans

set_option cleanup.letToHave false in
/-- The structure-sheaf-linear Picard structure `linearFlat` on the derived-dual
Picard stack `Pflat` is linearly equivalent to the module-quotient Picard stack
of the good two-term truncation of a cochain representative of the derived dual
by a single Picard morphism `picardModel` which is a fibrewise equivalence with
monoidal scalar comparisons compatible with scalar addition, and that same
`picardModel` is the actual derived comparison in the sense of
`linearPicardComparisonMatchesDerived`. -/
def hasDerivedLinearPicardEquivalence {Base : Scheme.{0}}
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
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (L : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (Pflat : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (hPflat : Pflat = dmStackDualPicard F hF hStk site hX v L)
    (trunc : Arrow Modules(FlatRing(site)))
    (hTrunc : trunc = (goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX v
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj (op L))))
    (moduleLinear : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site)
      (abelianQuotientStack FlatTopology(F, site)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.left)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.right)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).map trunc.hom)))
    (hMod : moduleLinear = (@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U))
      _ _ trunc.hom).choose)
    (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Pflat) :
    Prop :=
  ∃ picardModel : PicardStackMorphism Pflat _
      (fun z => linearFlat.monoidal z.as.unop)
      (fun z => moduleLinear.monoidal z.as.unop)
      (fun z => linearFlat.symmetric z.as.unop)
      (fun z => moduleLinear.symmetric z.as.unop)
      (fun f => linearFlat.restrictionMonoidal f)
      (fun f => moduleLinear.restrictionMonoidal f),
    (∀ z : AsSmall.{1} F.CoGrothendieck,
      (picardModel.toStrongTrans.app ⟨op z⟩).toFunctor.IsEquivalence) ∧
    (∃ scalarModel : PicardStackScalarCompatibility linearFlat moduleLinear picardModel,
      (∀ (z : AsSmall.{1} F.CoGrothendieck) (s : (FlatRing(site)).obj.obj (op z)),
        letI := linearFlat.monoidal z
        letI := moduleLinear.monoidal z
        letI := linearFlat.symmetric z
        letI := moduleLinear.symmetric z
        letI := picardModel.braided ⟨op z⟩
        letI := linearFlat.scalarMonoidal z s
        letI := moduleLinear.scalarMonoidal z s
        CategoryTheory.NatTrans.IsMonoidal ((scalarModel.scalarIso z s).hom)) ∧
      (∀ (z : AsSmall.{1} F.CoGrothendieck) (s t : (FlatRing(site)).obj.obj (op z))
        (x : Pflat.obj ⟨op z⟩),
        letI := linearFlat.monoidal z
        letI : CategoryTheory.MonoidalCategory _ := moduleLinear.monoidal z
        letI := linearFlat.symmetric z
        letI := moduleLinear.symmetric z
        let Gp := (picardModel.toStrongTrans.app ⟨op z⟩).toFunctor
        letI := picardModel.braided ⟨op z⟩
        (scalarModel.scalarIso z (s + t)).hom.app x ≫
            (moduleLinear.scalarAdd z s t).hom.app (Gp.obj x) =
          Gp.map ((linearFlat.scalarAdd z s t).hom.app x) ≫
            CategoryTheory.Functor.OplaxMonoidal.δ Gp _ _ ≫
            CategoryTheory.MonoidalCategory.tensorHom
              ((scalarModel.scalarIso z s).hom.app x)
              ((scalarModel.scalarIso z t).hom.app x))) ∧
    linearPicardComparisonMatchesDerived F hF hStk site hX v L Pflat hPflat trunc hTrunc
      moduleLinear hMod linearFlat picardModel

set_option cleanup.letToHave false in
/-- `hasDerivedLinearPicardEquivalence` holds exactly when there is a single Picard
morphism picardModel that is a fibrewise equivalence with monoidal, additive scalar
compatibility and satisfies `linearPicardComparisonMatchesDerived`. -/
theorem hasDerivedLinearPicardEquivalence_iff {Base : Scheme.{0}}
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
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (L : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (Pflat : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (hPflat : Pflat = dmStackDualPicard F hF hStk site hX v L)
    (trunc : Arrow Modules(FlatRing(site)))
    (hTrunc : trunc = (goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX v
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj (op L))))
    (moduleLinear : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site)
      (abelianQuotientStack FlatTopology(F, site)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.left)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.right)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).map trunc.hom)))
    (hMod : moduleLinear = (@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U))
      _ _ trunc.hom).choose)
    (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Pflat) :
    hasDerivedLinearPicardEquivalence F hF hStk site hX v L Pflat hPflat trunc hTrunc
        moduleLinear hMod linearFlat ↔
      ∃ picardModel : PicardStackMorphism Pflat _
          (fun z => linearFlat.monoidal z.as.unop)
          (fun z => moduleLinear.monoidal z.as.unop)
          (fun z => linearFlat.symmetric z.as.unop)
          (fun z => moduleLinear.symmetric z.as.unop)
          (fun f => linearFlat.restrictionMonoidal f)
          (fun f => moduleLinear.restrictionMonoidal f),
        (∀ z : AsSmall.{1} F.CoGrothendieck,
          (picardModel.toStrongTrans.app ⟨op z⟩).toFunctor.IsEquivalence) ∧
        (∃ scalarModel : PicardStackScalarCompatibility linearFlat moduleLinear picardModel,
          (∀ (z : AsSmall.{1} F.CoGrothendieck) (s : (FlatRing(site)).obj.obj (op z)),
            letI := linearFlat.monoidal z
            letI := moduleLinear.monoidal z
            letI := linearFlat.symmetric z
            letI := moduleLinear.symmetric z
            letI := picardModel.braided ⟨op z⟩
            letI := linearFlat.scalarMonoidal z s
            letI := moduleLinear.scalarMonoidal z s
            CategoryTheory.NatTrans.IsMonoidal ((scalarModel.scalarIso z s).hom)) ∧
          (∀ (z : AsSmall.{1} F.CoGrothendieck) (s t : (FlatRing(site)).obj.obj (op z))
            (x : Pflat.obj ⟨op z⟩),
            letI := linearFlat.monoidal z
            letI : CategoryTheory.MonoidalCategory _ := moduleLinear.monoidal z
            letI := linearFlat.symmetric z
            letI := moduleLinear.symmetric z
            let Gp := (picardModel.toStrongTrans.app ⟨op z⟩).toFunctor
            letI := picardModel.braided ⟨op z⟩
            (scalarModel.scalarIso z (s + t)).hom.app x ≫
                (moduleLinear.scalarAdd z s t).hom.app (Gp.obj x) =
              Gp.map ((linearFlat.scalarAdd z s t).hom.app x) ≫
                CategoryTheory.Functor.OplaxMonoidal.δ Gp _ _ ≫
                CategoryTheory.MonoidalCategory.tensorHom
                  ((scalarModel.scalarIso z s).hom.app x)
                  ((scalarModel.scalarIso z t).hom.app x))) ∧
        linearPicardComparisonMatchesDerived F hF hStk site hX v L Pflat hPflat trunc hTrunc
          moduleLinear hMod linearFlat picardModel :=
  Iff.rfl

set_option cleanup.letToHave false in
/-- The derived-dual Picard stack of the relative cotangent complex carries a
structure-sheaf-linear Picard structure that is linearly equivalent to the
module-quotient Picard stack of the good two-term truncation of a cochain
representative of the derived dual, with monoidal scalar comparisons compatible
with scalar addition. The linear equivalence is the actual derived comparison:
it satisfies `hasDerivedLinearPicardEquivalence`, so a single Picard morphism is
the fibrewise equivalence, carries the scalar compatibility, and is tied to
the scalar extension comparison, its
from-truncation comparison and the localized representative isomorphism, with
inverse orientation. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge"]
theorem derivedDualLinearPicardBridge {Base : Scheme.{0}}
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
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (Pflat : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (hPflat : Pflat = dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (A.cotangentObject hX hS))
    (trunc : Arrow Modules(FlatRing(site)))
    (hTrunc : trunc = (goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op (A.cotangentObject hX hS)))))
    (moduleLinear : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site)
      (abelianQuotientStack FlatTopology(F, site)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.left)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.right)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).map trunc.hom)))
    (hMod : moduleLinear = (@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U))
      _ _ trunc.hom).choose) :
    ∃ linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Pflat,
      hasDerivedLinearPicardEquivalence F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (A.cotangentObject hX hS) Pflat hPflat trunc hTrunc moduleLinear hMod
        linearFlat := by
  classical
  subst hPflat
  subst hTrunc
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1) := fun U => inferInstance
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1) :=
    fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _ _
  obtain ⟨u, hu, hw⟩ :=
    derivedTie_exists FlatRing(site)
      ((DmStackDualComplex F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
          (op (A.cotangentObject hX hS)))
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (A.cotangentObject hX hS))
      (HodgeAtoms.dmStackDualPicard_eq F hF hStk site hX _ _)
  obtain ⟨L, picardModel, hpiceq, hEquiv, scalarModel, hmono, hadd⟩ :=
    linearPicardTransport moduleLinear u hu
      (fun c => HodgeAtoms.dmStackDualPicard_isGroupoid F hF hStk site hX _ _ c)
      (HodgeAtoms.dmStackDualPicard_isStack F hF hStk site hX _ _)
  refine ⟨L, picardModel, hEquiv, ⟨scalarModel, hmono, hadd⟩, ?_⟩
  unfold linearPicardComparisonMatchesDerived
  rw [← hpiceq] at hw
  exact hw


set_option cleanup.letToHave false in
/-- The linear structure on the derived-dual Picard stack is available for the derived
dual of any object of the étale derived category, not only the relative cotangent
object: there is a structure-sheaf-linear Picard structure on `Pflat` together with a
single Picard morphism that is a fibrewise equivalence with monoidal scalar
comparisons and satisfies the derived-comparison tie. -/
theorem derivedDualLinearPicardBridgeOfAny {Base : Scheme.{0}}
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
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (Pflat : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (hPflat : Pflat = dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos_exists F hF hStk site hX).choose E)
    (trunc : Arrow Modules(FlatRing(site)))
    (hTrunc : trunc = (goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos_exists F hF hStk site hX).choose (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op E))))
    (moduleLinear : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site)
      (abelianQuotientStack FlatTopology(F, site)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.left)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.right)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).map trunc.hom)))
    (hMod : moduleLinear = (@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U))
      _ _ trunc.hom).choose) :
    ∃ linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Pflat,
      hasDerivedLinearPicardEquivalence F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos_exists F hF hStk site hX).choose
        E Pflat hPflat trunc hTrunc moduleLinear hMod linearFlat := by
  classical
  subst hPflat
  subst hTrunc
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1) := fun U => inferInstance
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1) :=
    fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _ _
  obtain ⟨u, hu, hw⟩ :=
    derivedTie_exists FlatRing(site)
      ((DmStackDualComplex F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos_exists F hF hStk site hX).choose
        (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
          (op E))
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos_exists F hF hStk site hX).choose E)
      (HodgeAtoms.dmStackDualPicard_eq F hF hStk site hX _ _)
  obtain ⟨L, picardModel, hpiceq, hEquiv, scalarModel, hmono, hadd⟩ :=
    linearPicardTransport moduleLinear u hu
      (fun c => HodgeAtoms.dmStackDualPicard_isGroupoid F hF hStk site hX _ _ c)
      (HodgeAtoms.dmStackDualPicard_isStack F hF hStk site hX _ _)
  refine ⟨L, picardModel, hEquiv, ⟨scalarModel, hmono, hadd⟩, ?_⟩
  unfold linearPicardComparisonMatchesDerived
  rw [← hpiceq] at hw
  exact hw

end HodgeAtoms.Stack
