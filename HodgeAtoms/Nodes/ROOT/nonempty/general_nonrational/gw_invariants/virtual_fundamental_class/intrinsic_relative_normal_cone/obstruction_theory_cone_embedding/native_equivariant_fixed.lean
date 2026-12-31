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

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.total_morphism_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_lift_action_cells

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)

set_option cleanup.letToHave false in
/-- Transport the native scalar compatibility to a fixed geometric map via the two action comparisons. -/
theorem nativeLift_of_models {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck) [hbce : bc.IsEquivalence]
    {N V : StackInGroupoids.{0}}
    {πN : StackInGroupoids.Hom N Y}
    {πV : StackInGroupoids.Hom V Y}
    (A : Cones.PointedContractingA1Action Y N πN p)
    (B : Cones.PointedContractingA1Action Y V πV p) :
    let R : Sheaf J CommRingCat.{1} := ⟨_, hR⟩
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
      ∀ φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor,
      (Pseudofunctor.CoGrothendieck.map φ ⋙ b.functor ≅
        a.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans)) →
      ∃ m : Cones.EquivariantMorphism A B, m.φ = φ := by
  intro R P Q a b LP LQ hA hB M K φ τ
  refine hA.elim fun ca ha => ?_
  refine hB.elim fun cb hb => ?_
  let f := Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans)
  have hf := totalStackMorphism_comp_comparison M.toStrongTrans
  have hproj : f ⋙ Pseudofunctor.CoGrothendieck.map (totalStackProj Q) =
      Pseudofunctor.CoGrothendieck.map (totalStackProj P) := by
    rw [← totalStackComparison_over Q, ← totalStackComparison_over P,
      ← Functor.assoc, show f ⋙ totalStackComparison Q = _ from hf,
      Functor.assoc, Pseudofunctor.CoGrothendieck.map_comp_forget]
  let θ : map (φ ≫ πV) ⋙ bc ≅ map πN ⋙ bc :=
    Functor.isoWhiskerRight (mapCompIso φ πV) bc ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map φ) cb.projection ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight τ (map (totalStackProj Q)) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft a.functor (eqToIso hproj) ≪≫ ca.projection.symm
  let ζ : map (A.zeroSection ≫ φ) ⋙ b.functor ≅ map B.zeroSection ⋙ b.functor :=
    Functor.isoWhiskerRight (mapCompIso A.zeroSection φ) b.functor ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map A.zeroSection) τ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ca.zero f ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft bc ((mapCompIso (scalarZeroSection LP) (totalStackMorphism M.toStrongTrans)).symm ≪≫
      coGrothendieckMapIso (totalStackZeroComparison LP LQ M K).1) ≪≫ cb.zero.symm
  refine (exists_strongTransIso_of_total_comp bc θ).elim fun σ hσ => ?_
  refine (exists_strongTransIso_of_total_comp b.functor ζ).elim fun η hη => ?_
  have cells := nativeLift_actionCells (hR := hR) bc A B a b LP LQ
    ca ha.1 ha.2 cb hb.1 hb.2 M K φ τ hproj θ ζ rfl rfl σ η hσ hη
  exact cells.elim fun α h => ⟨⟨φ, σ, η, α, h.1, h.2.1, h.2.2.1, h.2.2.2⟩, rfl⟩

set_option cleanup.letToHave false in
/-- Transport the native scalar compatibility to a fixed geometric map via the two action comparisons. -/
theorem nativeEquivariantLift_fixed {Base : Scheme.{0}}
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
      ∀ φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor,
      (Pseudofunctor.CoGrothendieck.map φ ⋙ b.functor ≅
        a.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans)) →
      ∃ m : Cones.EquivariantMorphism A B, m.φ = φ := by
  intro X J R bc P Q a b LP LQ hA hB M K φ τ
  have := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  have hbc : bc.IsEquivalence :=
    Functor.isEquivalence_trans (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}) D.eSite.inverse
  exact nativeLift_of_models (X := X) (J := J) (hR := D.hR) (hbce := hbc) bc A B a b LP LQ hA hB M K φ τ

end HodgeAtoms.Stack
