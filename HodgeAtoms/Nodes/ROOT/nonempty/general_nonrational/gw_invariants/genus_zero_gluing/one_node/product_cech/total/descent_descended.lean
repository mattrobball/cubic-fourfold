module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.cotangent_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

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

/-- The descended map of , followed by the map to the cotangent complex of the composite of the
Čech maps, is written with the descended cotangent maps of the two chosen squares of Čech nerves. -/
@[blueprint "HodgeAtoms.Stack.productCechDescent_descended"]
theorem productCechDescent_descended {K : Type} [Field K] {X B D : StackInGroupoids.{0}}
    {Y : Scheme.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    {y : Y ⟶ Spec (CommRingCat.of K)}
    {d : StackInGroupoids.Hom D (schemeStack (Spec (CommRingCat.of K)))} {π : StackInGroupoids.Hom B D}
    {p : StackInGroupoids.Hom X B}
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
    (T : StackCotangentTransitivityForComposite p π hX hB hD G F)
    {t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor}
    {dt : t ≫ schemeStackMap y ≅ p.vcomp π ≫ d}
    (I : RelativeDmCotangentPresentationMap A F t d dt) :
    (RelativeDmCotangentDescent (SDM Y) hX hS hD (schemeStackMap y) (p.vcomp π) t d dt A F).val ≫
        dmCotangentToCechComposite hX hB hD G F T.chartComparison =
      ringedToposCotangentDescendedMap
        (relativeCotangentAugmentation (SDM Y).isAlgebraicStack
          (𝟙 (schemeStack Y).toSchPseudofunctor) (stackIdentity_isRepresentable (schemeStack Y))
          A.source (SDM Y))
        (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) F.source hX)
        (inducedEtaleRingedToposMorphism t (SDM Y) hX)
        (Ringed (relativeCechSquareSourceMap (SDM Y).isAlgebraicStack hX.isAlgebraicStack
          (𝟙 (schemeStack Y).toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable (schemeStack Y)) (stackIdentity_isRepresentable X)
          t t ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) t).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t).symm)
          A.source F.source I.sourceMap I.sourceComm))
        (Ringed (smoothAtlasCechMap d hD hS A.base F.base I.baseMap I.baseComm))
        (Ringed (presentationCechMap (SDM Y) hS A))
        (Ringed (presentationCechMap hX hD F))
        (I.totalSquares (SDM Y) hX hS hD).2.choose_spec.choose_spec.choose
        (I.totalSquares (SDM Y) hX hS hD).1.choose_spec.choose ≫
        (dmDerivedPullbackIdentityIso X hX).inv.app
          ((unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
              (stackIdentity_isRepresentable X) F.source hX)).obj
            (ringedToposCotangentComplex.{1} (Ringed (presentationCechMap hX hD F)))) ≫
        ringedToposCotangentDescendedMap
          (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) F.source hX)
          (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) G.source hX)
          (inducedEtaleRingedToposMorphism (𝟙 X.toSchPseudofunctor) hX hX)
          (Ringed (relativeCechSquareSourceMap hX.isAlgebraicStack hX.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X)
            (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (𝟙 X.toSchPseudofunctor)).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (𝟙 X.toSchPseudofunctor)).symm)
            F.source G.source T.chartComparison.sourceMap T.chartComparison.sourceComm))
          (RingedToposMorphism.id _)
          (Ringed (presentationCechMap hX hD F))
          ((Ringed (smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap
              T.chartComparison.baseComm)).comp (Ringed (presentationCechMap hX hB G)))
          (T.chartComparison.totalSquares hX hX hD hB).2.choose_spec.choose_spec.choose
          ((T.chartComparison.totalSquares hX hX hD hB).1.choose_spec.choose.trans
            (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) := by
  have hval := (relativeDmCotangent_pasting (SDM Y) hX hX hS hD hD t d
    (𝟙 X.toSchPseudofunctor) (𝟙 D.toSchPseudofunctor) dt
    ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (p.vcomp π)).trans
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (p.vcomp π)).symm) A F F).2.2 I
  rw [hval, productCechDmCotangent_descended hX hB hD G F T,
    productCechCotangentMap_descended hX hD hS A F I]
  rfl

end HodgeAtoms.Stack
