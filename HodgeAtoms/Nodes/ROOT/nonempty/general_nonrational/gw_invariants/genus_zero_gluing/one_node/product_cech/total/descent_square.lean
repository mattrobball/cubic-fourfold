module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.total.cell_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.total.descended_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.total.descent_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open CategoryTheory.Sheaf
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1

local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- If the square of Čech nerves over `Y` is pasted from the chosen square of `I` and the chosen square of the
chart comparison, then its descended cotangent map is the descended map of `t` followed by the map to the
cotangent complex of the composite. -/
@[blueprint "HodgeAtoms.Stack.exists_productCechDescent_square"]
theorem exists_productCechDescent_square {K : Type} [Field K] {X B D : StackInGroupoids.{0}}
    {Y : Scheme.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    {y : Y ⟶ Spec (CommRingCat.of K)}
    {d : StackInGroupoids.Hom D (schemeStack (Spec (CommRingCat.of K)))} {π : StackInGroupoids.Hom B D}
    {v : StackInGroupoids.Hom B (schemeStack Y)} {p : StackInGroupoids.Hom X B}
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
    (T : StackCotangentTransitivityForComposite p π hX hB hD G F)
    {t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor}
    {dt : t ≫ schemeStackMap y ≅ p.vcomp π ≫ d}
    (I : RelativeDmCotangentPresentationMap A F t d dt)
    (m : G.base.U ⟶ A.source.U) (em : SchemeMap m ≫ A.source.map ≅ G.base.map ≫ v)
    (δ : RingedToposMorphism.Iso
      ((Ringed (presentationCechMap (SDM Y) hS A)).comp (Ringed (presentationCechMap hX hB G ≫
        smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em)))
      ((Ringed (smoothAtlasCechMap d hD hS A.base F.base I.baseMap I.baseComm)).comp
        ((Ringed (smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap
          T.chartComparison.baseComm)).comp (Ringed (presentationCechMap hX hB G)))))
    (σP : RingedToposMorphism.Iso
      (Ringed (presentationCechMap hX hB G ≫
        smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em))
      (RingedToposMorphism.comp (Ringed (relativeCechSquareSourceMap (SDM Y).isAlgebraicStack hX.isAlgebraicStack
          (𝟙 (schemeStack Y).toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable (schemeStack Y)) (stackIdentity_isRepresentable X)
          t t ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) t).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t).symm)
          A.source F.source I.sourceMap I.sourceComm))
        (Ringed (relativeCechSquareSourceMap hX.isAlgebraicStack hX.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X)
            (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (𝟙 X.toSchPseudofunctor)).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (𝟙 X.toSchPseudofunctor)).symm)
            F.source G.source T.chartComparison.sourceMap T.chartComparison.sourceComm))))
    (h : RingedToposChartCellPastes δ (I.totalSquares (SDM Y) hX hS hD).1.choose_spec.choose
      ((T.chartComparison.totalSquares hX hX hD hB).1.choose_spec.choose.trans
        (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) σP
      (ringedToposIsoSymm (RingedToposMorphism.rightUnitor _))) :
    let ε := relativeCotangentAugmentation (SDM Y).isAlgebraicStack (𝟙 (schemeStack Y).toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack Y)) A.source (SDM Y)
    let ε' := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX
    let η := inducedEtaleRingedToposMorphism t (SDM Y) hX
    ∃ e, ringedToposCotangentDescendedMap ε ε' η _ _ _ _ e δ =
      (RelativeDmCotangentDescent (SDM Y) hX hS hD (schemeStackMap y) (p.vcomp π) t d dt A F).val ≫
        dmCotangentToCechComposite hX hB hD G F T.chartComparison := by
  intro ε ε' η
  have hι := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{1}.2.1
    (inducedEtaleRingedToposMorphism (𝟙 X.toSchPseudofunctor) hX hX)
  have h1 := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{1}.2.1
    (RingedToposMorphism.id (structureSheafCommRing X.toSchPseudofunctor))
  let := hι.choose
  let := hι.choose_spec
  let := h1.choose
  let := h1.choose_spec
  obtain ⟨e, he⟩ := exists_ringedToposCotangentDescendedMap_unit (ε₁ := ε) (ε₃ := ε') (η := η)
    (etaleRingedToposIdentityIso X hX) (I.totalSquares (SDM Y) hX hS hD).2.choose_spec.choose_spec.choose
    (T.chartComparison.totalSquares hX hX hD hB).2.choose_spec.choose_spec.choose h
  have hval := productCechDescent_descended hX hB hD hS A G F T I
  rw [dmDerivedPullbackIdentityIso_eq] at hval
  exact ⟨e, he.trans hval.symm⟩

end HodgeAtoms.Stack
