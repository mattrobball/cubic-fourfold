module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.comm_ring_sheaf_universe_lift
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "RingOnSchemes(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj

set_option quotPrecheck false in
local notation "NativeDomain(" B ", " F ", " P ")" =>
  TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1} (scalarProdSnd (RingOnSchemes(B)) F) (totalStackProj P)

set_option quotPrecheck false in
local notation "NativeProjection(" B ", " F ", " P ")" =>
  TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd (RingOnSchemes(B)) F) (totalStackProj P)

/-- Comparison maps over the test schemes for the geometric affine-line action and
the native action of a structure-sheaf-linear total Picard stack. -/
@[blueprint "intrinsic_cone_action_comparison_maps"]
structure IntrinsicConeActionComparisonMaps {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    {πN : StackInGroupoids.Hom N X}
    (actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic)
    (baseComparison : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck)
    (model : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck) where
  domain : (HodgeAtoms.Cones.actionDomain X N πN baseMap).CoGrothendieck ≌
    (NativeDomain(Base, Fbig, Pic)).CoGrothendieck
  scalars : (HodgeAtoms.Cones.a1OfX X baseMap).CoGrothendieck ≌
    (scalarProdPseudofunctor (RingOnSchemes(Base)) Fbig).CoGrothendieck
  scalarOverBase :
    Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) baseMap) ⋙ baseComparison ≅
    scalars.functor ⋙ Pseudofunctor.CoGrothendieck.map (scalarProdSnd (RingOnSchemes(Base)) Fbig)
  scalarsOverTests :
    scalars.functor ⋙
      Pseudofunctor.CoGrothendieck.forget (scalarProdPseudofunctor (RingOnSchemes(Base)) Fbig) ⋙
      Over.forget Base =
    Pseudofunctor.CoGrothendieck.forget (HodgeAtoms.Cones.a1OfX X baseMap)
  coordinate (q : (HodgeAtoms.Cones.a1OfX X baseMap).CoGrothendieck) :
    let image := scalars.functor.obj q
    let point : q.base ⟶ AffineSpace PUnit.{1} Base := q.fiber.fst.down.as
    let sameTest : image.base.left = q.base := congrArg (fun H => H.obj q) scalarsOverTests
    sameTest ▸ image.fiber.1.as.down = point.appTop (AffineSpace.coord Base PUnit.unit)
  scalarProjection :
    Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) baseMap) πN) ⋙
      scalars.functor ≅
    domain.functor ⋙ Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.fst.{2, 1, 0, 1} (scalarProdSnd (RingOnSchemes(Base)) Fbig) (totalStackProj Pic))
  projection : Pseudofunctor.CoGrothendieck.map πN ⋙ baseComparison ≅
    model.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackProj Pic)
  zero : Pseudofunctor.CoGrothendieck.map actN.zeroSection ⋙ model.functor ≅
    baseComparison ⋙ Pseudofunctor.CoGrothendieck.map (scalarZeroSection L)
  action : Pseudofunctor.CoGrothendieck.map actN.action ⋙ model.functor ≅
    domain.functor ⋙ Pseudofunctor.CoGrothendieck.map (scalarInducedTotalStackAffineLineAction L).1
  actedOn : Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} _ πN) ⋙ model.functor ≅
    domain.functor ⋙ Pseudofunctor.CoGrothendieck.map (NativeProjection(Base, Fbig, Pic))
  domainOverTests : domain.functor ⋙
      Pseudofunctor.CoGrothendieck.forget (NativeDomain(Base, Fbig, Pic)) ⋙ Over.forget Base =
    Pseudofunctor.CoGrothendieck.forget (HodgeAtoms.Cones.actionDomain X N πN baseMap)

end HodgeAtoms.Stack
