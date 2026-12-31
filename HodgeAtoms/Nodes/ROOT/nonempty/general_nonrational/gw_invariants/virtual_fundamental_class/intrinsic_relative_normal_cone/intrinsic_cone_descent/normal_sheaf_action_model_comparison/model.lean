module

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentAux
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_presentation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.inverse_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.total_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_postcompose

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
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
set_option backward.isDefEq.respectTransparency false in
theorem normalChangePresentation {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    {N : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom N (StackOver.ofSlice F hF hStk).X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action _ N π (StackOver.ofSlice F hF hStk).toBase)
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    (Pflat Q : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (moduleLinear : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Q)
    (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Pflat)
    (picardModel : PicardStackMorphism Pflat Q
      (fun z => linearFlat.monoidal z.as.unop)
      (fun z => moduleLinear.monoidal z.as.unop)
      (fun z => linearFlat.symmetric z.as.unop)
      (fun z => moduleLinear.symmetric z.as.unop)
      (fun f => linearFlat.restrictionMonoidal f)
      (fun f => moduleLinear.restrictionMonoidal f))
    (hPicEquiv : ∀ z : AsSmall.{1} F.CoGrothendieck,
      (picardModel.toStrongTrans.app ⟨op z⟩).toFunctor.IsEquivalence)
    (scalarModel : PicardStackScalarCompatibility linearFlat moduleLinear picardModel) :
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let e := cotangentBigFlatSiteEquivalence F
    let Fbig := (F.comp catULift.{1}).comp catObjectULift.{2}
    let E := sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse
    let transport := fun (Y : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
        (L : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Y) =>
      (linearPicard_siteEquivalence e (cotangentBigFlatSiteEquivalence_inducedTopology F site)
        ⟨_, cotangentBigFlatSiteEquivalence_isSheaf F⟩ FlatRing(site)
        (cotangentBigFlatSiteEquivalence_ringIso F site) Y L).choose
    let Y := e.functor.op.toPseudofunctor.comp Q
    let Z := e.functor.op.toPseudofunctor.comp Pflat
    ∀ (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) Y).CoGrothendieck)
      (C : IntrinsicConeActionComparisonMaps act (transport Q moduleLinear) E m),
      intrinsicConeScalarUnitZeroComparison C → intrinsicConeScalarMulComparison C →
      ∃ (model : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Z).CoGrothendieck)
        (comparison : IntrinsicConeActionComparisonMaps act (transport Pflat linearFlat) E model),
        intrinsicConeScalarUnitZeroComparison comparison ∧ intrinsicConeScalarMulComparison comparison ∧
        Nonempty (model.functor ⋙ totalStackComparison Z ⋙ coGrothendieckPrecomp e.functor Pflat ⋙
          map picardModel.toStrongTrans ≅
          m.functor ⋙ totalStackComparison Y ⋙ coGrothendieckPrecomp e.functor Q) := by
  intro e Fbig E transport Y Z m C h1 hm
  obtain ⟨G, ⟨k⟩, hg, ⟨r⟩⟩ := normalInverseReindex e
    (cotangentBigFlatSiteEquivalence_inducedTopology F site)
    ⟨_, cotangentBigFlatSiteEquivalence_isSheaf F⟩ FlatRing(site)
    (cotangentBigFlatSiteEquivalence_ringIso F site)
    Pflat Q linearFlat moduleLinear picardModel scalarModel hPicEquiv
  let T := map (totalStackMorphism G.toStrongTrans)
  let i : T ⋙ totalStackComparison Z ≅ totalStackComparison Y ⋙ map G.toStrongTrans :=
    (normalTotalNaturality G.toStrongTrans).some
  have := totalStackComparison_isEquivalence Y
  have := totalStackComparison_isEquivalence Z
  have := Functor.isEquivalence_of_iso i.symm
  have ht := Functor.isEquivalence_of_comp_right T (totalStackComparison Z)
  obtain ⟨C', hu, hmul⟩ := normalScalarPostcompose act (transport Q moduleLinear)
    (transport Pflat linearFlat) G k ht E m C h1 hm
  refine ⟨m.trans T.asEquivalence, C', hu, hmul, ⟨?_⟩⟩
  exact Functor.isoWhiskerLeft m.functor
    (Functor.isoWhiskerRight i (coGrothendieckPrecomp e.functor Pflat ⋙
      map picardModel.toStrongTrans) ≪≫ Functor.isoWhiskerLeft (totalStackComparison Y) r)

end HodgeAtoms.Stack
