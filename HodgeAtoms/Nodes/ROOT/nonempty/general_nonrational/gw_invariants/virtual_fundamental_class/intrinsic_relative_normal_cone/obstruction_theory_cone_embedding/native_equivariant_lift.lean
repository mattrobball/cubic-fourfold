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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentAux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import Mathlib.Analysis.Complex.Basic

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.chart_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_equivariant_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.total_morphism_comparison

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
/-- Given a scalar-compatible map on the common native site, realize its total
functor by an equivariant map of the two geometric models. -/
theorem nativeEquivariantLift {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (D : IntrinsicConeDescentSiteData F hF hStk site)
    {N V : StackInGroupoids.{0}}
    {πN : StackInGroupoids.Hom N (StackOver.ofSlice F hF hStk).X}
    {πV : StackInGroupoids.Hom V (StackOver.ofSlice F hF hStk).X}
    (A : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X N πN (StackOver.ofSlice F hF hStk).toBase)
    (B : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X V πV (StackOver.ofSlice F hF hStk).toBase) :
    let X := (F.comp (catULift.{1})).comp (catObjectULift.{2})
    let J := (Pseudofunctor.CoGrothendieck.forget X).inducedTopology (Scheme.fppfTopology.over Base)
    let R : Sheaf J CommRingCat.{1} := ⟨_, D.hR⟩
    let bc := sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ D.eSite.inverse
    ∀ {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1,2}}
      (a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
      (b : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Q).CoGrothendieck)
      (LP : StructureSheafLinearPicardStack J R P)
      (LQ : StructureSheafLinearPicardStack J R Q),
      comparesIntrinsicConeScalarAction A LP bc a →
      comparesIntrinsicConeScalarAction B LQ bc b →
      ∀ (M : PicardStackMorphism P Q
        (fun z => LP.monoidal z.as.unop) (fun z => LQ.monoidal z.as.unop)
        (fun z => LP.symmetric z.as.unop) (fun z => LQ.symmetric z.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f)),
      PicardStackScalarCompatibility LP LQ M →
      ∃ m : Cones.EquivariantMorphism A B,
        Nonempty ((a.functor ⋙ totalStackComparison (X := X) P) ⋙
          Pseudofunctor.CoGrothendieck.map M.toStrongTrans ≅
          Pseudofunctor.CoGrothendieck.map m.φ ⋙ (b.functor ⋙ totalStackComparison (X := X) Q)) := by
  intro X J R bc P Q a b LP LQ hA hB M hM
  obtain ⟨ca, _, _⟩ := id hA
  obtain ⟨cb, _, _⟩ := id hB
  have := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  have hbc : bc.IsEquivalence :=
    Functor.isEquivalence_trans (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}) D.eSite.inverse
  let f := Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans)
  have hf := totalStackMorphism_comp_comparison M.toStrongTrans
  have hproj : f ⋙ Pseudofunctor.CoGrothendieck.map (totalStackProj Q) =
      Pseudofunctor.CoGrothendieck.map (totalStackProj P) := by
    rw [← totalStackComparison_over Q, ← totalStackComparison_over P,
      ← Functor.assoc, show f ⋙ totalStackComparison Q = _ from hf,
      Functor.assoc, Pseudofunctor.CoGrothendieck.map_comp_forget]
  let ψ := a.functor ⋙ f
  let hs : ψ ⋙ Pseudofunctor.CoGrothendieck.map (totalStackProj Q) ≅
      Pseudofunctor.CoGrothendieck.map πN ⋙ bc :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft a.functor (eqToIso hproj) ≪≫ ca.projection.symm
  obtain ⟨φ, τ, _, _⟩ := exists_chartMap_of_totalFunctor πN πV
    (Pseudofunctor.CoGrothendieck.map (totalStackProj Q)) bc
    (Functor.FullyFaithful.ofFullyFaithful bc) ψ b cb.projection.symm hs
  obtain ⟨m, hm⟩ := nativeEquivariantLift_fixed F hF hStk site D A B a b LP LQ hA hB M hM φ τ
  refine ⟨m, ?_⟩
  rw [hm]
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft a.functor (eqToIso hf.symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight τ.symm _ ≪≫
    Functor.associator _ _ _⟩

end HodgeAtoms.Stack
