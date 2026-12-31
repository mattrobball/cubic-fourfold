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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.comparison_composition_geometric_cells.equivariant_total
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner_mul

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

set_option cleanup.letToHave false in
/-- Construct action intertwiners for prescribed projection and zero comparisons. -/
theorem nativeLift_actionCells {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck) [bc.IsEquivalence]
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
      ∀ (ca : IntrinsicConeActionComparisonMaps A LP bc a),
      intrinsicConeScalarUnitZeroComparison ca → intrinsicConeScalarMulComparison ca →
      ∀ (cb : IntrinsicConeActionComparisonMaps B LQ bc b),
      intrinsicConeScalarUnitZeroComparison cb → intrinsicConeScalarMulComparison cb →
      ∀ (M : PicardStackMorphism P Q
        (fun z => LP.monoidal z.as.unop) (fun z => LQ.monoidal z.as.unop)
        (fun z => LP.symmetric z.as.unop) (fun z => LQ.symmetric z.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f)),
      ∀ K : PicardStackScalarCompatibility LP LQ M,
      ∀ φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor,
      ∀ τ : Pseudofunctor.CoGrothendieck.map φ ⋙ b.functor ≅
        a.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans),
  let f := map (totalStackMorphism M.toStrongTrans)
  ∀ hproj : f ⋙ map (totalStackProj Q) = map (totalStackProj P),
  ∀ (θ : map (φ ≫ πV) ⋙ bc ≅ map πN ⋙ bc)
    (ζ : map (A.zeroSection ≫ φ) ⋙ b.functor ≅ map B.zeroSection ⋙ b.functor),
  θ = (
    Functor.isoWhiskerRight (mapCompIso φ πV) bc ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map φ) cb.projection ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight τ (map (totalStackProj Q)) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft a.functor (eqToIso hproj) ≪≫ ca.projection.symm) →
  ζ = (
    Functor.isoWhiskerRight (mapCompIso A.zeroSection φ) b.functor ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map A.zeroSection) τ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ca.zero f ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft bc ((mapCompIso (scalarZeroSection LP) (totalStackMorphism M.toStrongTrans)).symm ≪≫
      coGrothendieckMapIso (totalStackZeroComparison LP LQ M K).1) ≪≫ cb.zero.symm) →
  ∀ (overX : φ ≫ πV ≅ πN) (zeroMod : A.zeroSection ≫ φ ≅ B.zeroSection),
    (∀ x, bc.map (totalModificationComponent overX x).hom = θ.hom.app x) →
    (∀ x, b.functor.map (totalModificationComponent zeroMod x).hom = ζ.hom.app x) →
  ∃ actMod : (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)),
    A.m T s ⋙ atTest(φ, T) ≅ atTest(φ, T) ⋙ B.m T s),
    (∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (z : fibre(N, T)),
    let u₁ := (N.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let u₂ := (V.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let φf := (φ.naturality f.op.toLoc).hom.toNatTrans
    (actMod T' (f.appTop s)).hom.app (u₁.obj z) ≫
      (B.m T' (f.appTop s)).map (φf.app z) ≫
      pullScalar(B, πV, p, f, s, atTest(φ, T).obj z) =
    atTest(φ, T').map (pullScalar(A, πN, p, f, s, z)) ≫
      φf.app ((A.m T s).obj z) ≫ u₂.map ((actMod T s).hom.app z)) ∧
    (∀ (T : Scheme.{0}) (z : fibre(N, T)),
    atTest(φ, T).map ((A.unitIso T).hom.app z) ≫ (actMod T 1).hom.app z =
      (B.unitIso T).hom.app (atTest(φ, T).obj z)) ∧
    (∀ (T : Scheme.{0}) (z : fibre(N, T)),
    atTest(φ, T).map ((A.zeroIso T).hom.app z) ≫
      (zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πN, T).obj z) =
    (actMod T 0).hom.app z ≫ (B.zeroIso T).hom.app (atTest(φ, T).obj z) ≫
      atTest(B.zeroSection, T).map ((overX.hom.as.app ⟨op T⟩).toNatTrans.app z)) ∧
    (∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : fibre(N, T)),
    (actMod T (s * t)).hom.app z ≫ (B.assocIso T s t).hom.app (atTest(φ, T).obj z) =
    atTest(φ, T).map ((A.assocIso T s t).hom.app z) ≫
      (actMod T s).hom.app ((A.m T t).obj z) ≫ (B.m T s).map ((actMod T t).hom.app z)) := by
  intro R P Q a b LP LQ ca ua ma cb ub mb M K φ τ f hproj θ ζ hθ hζ σ η hσ hη
  obtain ⟨α, hα⟩ := nativeLift_intertwiner_exists bc A B a b LP LQ ca cb M K φ τ
  exact ⟨α, nativeLift_intertwiner_natural bc A B a b LP LQ ca cb M K φ τ α hα,
    nativeLift_intertwiner_unit bc A B a b LP LQ ca ua cb ub M K φ τ α hα,
    nativeLift_intertwiner_zero bc A B a b LP LQ ca ua cb ub M K φ τ hproj θ ζ hθ hζ σ η hσ hη α hα,
    nativeLift_intertwiner_mul bc A B a b LP LQ ca ma cb mb M K φ τ α hα⟩

end HodgeAtoms.Stack
