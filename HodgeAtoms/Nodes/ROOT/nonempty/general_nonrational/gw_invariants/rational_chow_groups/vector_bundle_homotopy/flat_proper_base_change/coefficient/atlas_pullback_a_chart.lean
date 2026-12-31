module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_pullback_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_a_chart_shrink
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_a_chart_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_a_chart_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The `A`-chart used in `flatProperAtlasGenericPullbackChartData`: a
locally Noetherian scheme with a representable étale chart of the inverse
image `Y' ×_Y V`, a flat map to the chart scheme `U_V`, and a single generic
point over the generic point of the inverse-image component `T`, whose
finite point fibre degree over `Y'` is a positive integer `t`. Step of
`stack_flat_proper_atlas_generic_pullback_chart_data`. -/
@[blueprint "stack_flat_proper_atlas_pullback_a_chart"]
theorem flatProperAtlasPullbackAChart {K : Type u} [Field K]
    {Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (V : IntegralClosedSubstack Y) (T : IntegralClosedSubstack Y')
    (hT : IsInverseImageComponent g V T)
    (U_V : Scheme.{u}) (hint : IsIntegral U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hgenV : ∀ η : U_V, η ∈ genericPoints U_V →
      IsSubstackGenericPointImage Y.X V.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
          (aV.vcomp (V.W.inclusionOver Y).left) η)) :
    ∃ (A : Scheme.{u}) (_ : IsLocallyNoetherian A) (a : A)
      (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
      (b : U_V) (φ : A ⟶ U_V) (t : ℕ)
      (pA : (schemeStack A).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left)),
      0 < t ∧
      IsRepresentableWith (HoldsViaSome @Etale) pA ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack A).toSchPseudofunctor)
          (G := Y'.X.toSchPseudofunctor))
        rA (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
          (V.W.inclusionOver Y).left))) ∧
      a ∈ genericPoints A ∧
      (∀ a' : A, IsSubstackGenericPointImage Y'.X T.W
        (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a') → a' = a) ∧
      b ∈ genericPoints U_V ∧
      Flat φ ∧
      φ a = b ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack A).toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (rA.vcomp g.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp
          (aV.vcomp (V.W.inclusionOver Y).left))) ∧
      IsSubstackGenericPointImage Y'.X T.W
        (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a) ∧
      IsSubstackGenericPointImage Y.X V.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
          (aV.vcomp (V.W.inclusionOver Y).left) b) ∧
      finitePointFiberDegree rA
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
          t := by
  obtain ⟨A0, _hA0, p0, _hp0E, _hp0S, _a0, _ha0gen, A, hA, s, u, _huet, a, hagen, _hua,
    hsagen, hsflat, rA, hrAiso, hpAet, hcompatY, _ha0T, haT⟩ :=
    flatProperChartPullbackAtlas hY hY' g hg V T hT U_V hint aV haV hgenV
  obtain ⟨Ω, haΩ, haΩgen, hΩspec, hΩnoeth⟩ :=
    flatProperAtlasPullbackAChartShrink hA a hagen
  haveI : IsLocallyNoetherian Ω.toScheme := inferInstance
  haveI : IsNoetherian Ω.toScheme := hΩnoeth
  set aΩ : Ω.toScheme := ⟨a, haΩ⟩ with haΩdef
  set rAΩ := (HodgeAtoms.schemeStackMap Ω.ι).vcomp rA with hrAΩdef
  set pAΩ := (HodgeAtoms.schemeStackMap Ω.ι).vcomp
    ((HodgeAtoms.schemeStackMap u).vcomp p0) with hpAΩdef
  have hptΩ (x : Ω.toScheme) :
      dmFiniteTypeProperStacks.pointOfScheme Y'.X Ω.toScheme rAΩ x =
        dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA (Ω.ι x) := by
    rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
    exact StackPoints.ofScheme_precomp rA Ω.ι x
  have haTΩ : IsSubstackGenericPointImage Y'.X T.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X Ω.toScheme rAΩ aΩ) := by
    rw [hptΩ]
    exact haT
  have hspecΩ : ∀ a' : Ω.toScheme, aΩ ⤳ a' := by
    intro a'
    exact (subtype_specializes_iff aΩ a').mpr (hΩspec (Ω.ι a') a'.2)
  have hpAΩet : IsRepresentableWith (HoldsViaSome @Etale) pAΩ :=
    compositionRepresentableEtale _ _
      (schemeStackMap_openImmersion_representableEtale Ω.ι) hpAet
  have hrAΩiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack Ω.toScheme).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
    rAΩ (pAΩ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
      (V.W.inclusionOver Y).left))) := by
    obtain ⟨i⟩ := hrAiso
    refine ⟨(Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (HodgeAtoms.schemeStackMap Ω.ι) i) ≪≫
      (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap Ω.ι)
        ((HodgeAtoms.schemeStackMap u).vcomp p0)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
          (V.W.inclusionOver Y).left)).symm⟩
  have hcompatΩ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack Ω.toScheme).toSchPseudofunctor)
      (G := Y.X.toSchPseudofunctor))
    (rAΩ.vcomp g.left)
    ((HodgeAtoms.schemeStackMap (Ω.ι ≫ s)).vcomp
      (aV.vcomp (V.W.inclusionOver Y).left))) := by
    obtain ⟨hc⟩ := hcompatY
    rw [schemeStackMap_comp_eq]
    refine ⟨(Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap Ω.ι)
          rA g.left) ≪≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (HodgeAtoms.schemeStackMap Ω.ι) hc) ≪≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (HodgeAtoms.schemeStackMap Ω.ι)
          (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap s) aV
            (V.W.inclusionOver Y).left)) ≪≫
        (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap Ω.ι)
          (HodgeAtoms.schemeStackMap s)
          (aV.vcomp (V.W.inclusionOver Y).left)).symm⟩
  have huniqΩ : ∀ a' : Ω.toScheme,
      IsSubstackGenericPointImage Y'.X T.W
        (dmFiniteTypeProperStacks.pointOfScheme Y'.X Ω.toScheme rAΩ a') → a' = aΩ := by
    intro a' ha'T
    exact flatProperAtlasPullbackAChartUnique hY hY' g V T Ω.toScheme aΩ rAΩ
      pAΩ hpAΩet hrAΩiso hspecΩ haTΩ a' ha'T
  have hpos : finitePointFiberDegree rAΩ
      ((HodgeAtoms.schemeStackMap (Ω.toScheme.fromSpecResidueField aΩ)).vcomp rAΩ) ≠ 0 :=
    flatProperAtlasPullbackAChartPos hY hY' g hg V T hT Ω.toScheme hΩnoeth aΩ rAΩ
      pAΩ hpAΩet hrAΩiso haTΩ huniqΩ
  refine ⟨Ω.toScheme, inferInstance, aΩ, rAΩ, s a, Ω.ι ≫ s,
    finitePointFiberDegree rAΩ
      ((HodgeAtoms.schemeStackMap (Ω.toScheme.fromSpecResidueField aΩ)).vcomp rAΩ),
    pAΩ, Nat.pos_of_ne_zero hpos, hpAΩet, hrAΩiso, haΩgen, huniqΩ, hsagen, ?_, rfl,
    hcompatΩ, haTΩ, hgenV (s a) hsagen, rfl⟩
  haveI : Etale Ω.ι := inferInstance
  exact Flat.comp Ω.ι s

end HodgeAtoms.Stack
