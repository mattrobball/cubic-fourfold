module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1

local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- Auxiliary: the cotangent map of a presentation map is the descended cotangent map
of its total square, for the square of `I`. -/
@[blueprint "HodgeAtoms.Stack.productCechCotangentMap_descended"]
theorem productCechCotangentMap_descended {K : Type} [Field K] {X B D : StackInGroupoids.{0}}
    {Y : Scheme.{0}} (hX : IsDeligneMumford X) (hD : IsAlgebraicStack D)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    {y : Y ⟶ Spec (CommRingCat.of K)}
    {d : StackInGroupoids.Hom D (schemeStack (Spec (CommRingCat.of K)))}
    {π : StackInGroupoids.Hom B D} {p : StackInGroupoids.Hom X B}
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    (F : RelativeDmCotangentPresentation (p.vcomp π))
    {t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor}
    {dt : t ≫ schemeStackMap y ≅ p.vcomp π ≫ d}
    (I : RelativeDmCotangentPresentationMap A F t d dt) :
    I.cotangentMap (SDM Y) hX hS hD =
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
        (I.totalSquares (SDM Y) hX hS hD).1.choose_spec.choose :=
  RelativeDmCotangentPresentationMap.cotangentMap_def I (SDM Y) hX hS hD



end HodgeAtoms.Stack
