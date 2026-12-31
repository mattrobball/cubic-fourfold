module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "Ground" => Spec (CommRingCat.of ℂ)

/-- On the ambient atlas the node map is represented by the projection
from the given node subscheme, and both schemes are smooth over the ground field. -/
theorem bigJFixed_smoothing_atlas {C M : StackOver Ground} {π : StackOver.Hom C M}
    (ambient : GWSmoothingAmbient π) :
    let v := ambient.inc.left.vcomp ambient.family.left
    let r := ambient.inclusion ≫ ambient.chart.family
    IsRepresentableWith (HoldsViaSome @Etale) ambient.toNodes ∧
    IsRepresentableWith (HoldsViaSome @Surjective) ambient.toNodes ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (ambient.toNodes.vcomp v) ((schemeStackMap r).vcomp ambient.chart.toBase)) ∧
    ∃ p : ambient.chart.base ⟶ Ground, Smooth p ∧ Smooth (r ≫ p) := by
  intro v r
  -- Step 1: `ambient.chart.toCurve` and `ambient.toNodes` are étale surjective, hence smooth atlases.
  have hchartCart : IsTwoCartesian ambient.chart.toCurve (schemeStackMap ambient.chart.family)
      ambient.family.left ambient.chart.toBase :=
    ⟨ambient.chart.cartesian.square, ambient.chart.cartesian.apex_eq,
      ambient.chart.cartesian.fst_heq, ambient.chart.cartesian.snd_heq⟩
  have htoCurveEtale : IsRepresentableWith (HoldsViaSome @Etale) ambient.chart.toCurve :=
    isRepresentableWith_fst_of_isTwoCartesian hchartCart ambient.etale
  have htoCurveSurj : IsRepresentableWith (HoldsViaSome @Surjective) ambient.chart.toCurve :=
    isRepresentableWith_fst_of_isTwoCartesian hchartCart ambient.covers
  have htoCurveSmooth : IsRepresentableWith (HoldsViaSome @Smooth) ambient.chart.toCurve :=
    ⟨htoCurveEtale.1, htoCurveEtale.2.1, fun T s => by
      obtain ⟨R, π', hπ'⟩ := htoCurveEtale.2.2 T s
      exact ⟨R, π', @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ'⟩⟩
  let aTotal : SmoothAtlas ambient.total.X.toSchPseudofunctor :=
    ⟨ambient.chart.curve, ambient.chart.toCurve, htoCurveSmooth, htoCurveSurj⟩
  have htoNodesEtale : IsRepresentableWith (HoldsViaSome @Etale) ambient.toNodes :=
    isRepresentableWith_fst_of_isTwoCartesian ambient.nodeSquare htoCurveEtale
  have htoNodesSurj : IsRepresentableWith (HoldsViaSome @Surjective) ambient.toNodes :=
    isRepresentableWith_fst_of_isTwoCartesian ambient.nodeSquare htoCurveSurj
  have htoNodesSmooth : IsRepresentableWith (HoldsViaSome @Smooth) ambient.toNodes :=
    ⟨htoNodesEtale.1, htoNodesEtale.2.1, fun T s => by
      obtain ⟨R, π', hπ'⟩ := htoNodesEtale.2.2 T s
      exact ⟨R, π', @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ'⟩⟩
  let aNodes : SmoothAtlas ambient.nodes.X.toSchPseudofunctor :=
    ⟨ambient.locus, ambient.toNodes, htoNodesSmooth, htoNodesSurj⟩
  have hb : IsRepresentableWith (HoldsViaSome @Smooth) ambient.chart.toBase :=
    ⟨ambient.etale.1, ambient.etale.2.1, fun T s => by
      obtain ⟨R, π', hπ'⟩ := ambient.etale.2.2 T s
      exact ⟨R, π', @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ'⟩⟩
  let aBase : SmoothAtlas ambient.base.X.toSchPseudofunctor :=
    ⟨ambient.chart.base, ambient.chart.toBase, hb, ambient.covers⟩
  have e₁ := nonempty_iso_of_isTwoCartesian ambient.nodeSquare
  have e₂ := nonempty_iso_of_isTwoCartesian hchartCart
  refine ⟨htoNodesEtale, htoNodesSurj, ?_, ambient.base.atlasStr aBase, ?_, ?_⟩
  · unfold r v
    rw [schemeStackMap_comp_eq]
    exact ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e₁.some _ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ e₂.some ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm⟩
  · exact (isSmoothOver_iff_forall_atlas ambient.base ambient.baseDM.1.isAlgebraicStack).mp
      ambient.smoothBase aBase
  · have h₁ := atlasStr_eq_comp_of_iso ambient.inc aNodes aTotal ambient.inclusion e₁
    have h₂ := atlasStr_eq_comp_of_iso ambient.family aTotal aBase ambient.chart.family e₂
    have hn : Smooth (ambient.nodes.atlasStr aNodes) :=
      (isSmoothOver_iff_forall_atlas ambient.nodes ambient.nodesDM.1.isAlgebraicStack).mp
        ambient.smoothNodes aNodes
    rw [h₁, h₂, ← Category.assoc] at hn
    exact hn

end HodgeAtoms.Stack
