module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_action_comparison_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option hygiene false in
set_option quotPrecheck false in
local notation "RR" => (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj

set_option hygiene false in
set_option quotPrecheck false in
local notation "TSND" => Pseudofunctor.CoGrothendieck.map
  (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd RR Fbig) (totalStackProj Pic))

set_option hygiene false in
set_option quotPrecheck false in
local notation "TACT" => Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)

set_option hygiene false in
set_option quotPrecheck false in
local notation "TSEC(" b ")" => (Pseudofunctor.CoGrothendieck.map (scalarSection (R := RR) (P := Pic) b)).obj

set_option cleanup.letToHave false in
/-- The one and zero cells agree under the fixed comparisons of pointed actions. -/
@[blueprint "intrinsic_cone_scalar_unit_zero_comparison"]
structure intrinsicConeScalarUnitZeroComparison {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    {πN : StackInGroupoids.Hom N X}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    {L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic}
    {baseComparison : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck}
    {model : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck}
    (compare : IntrinsicConeActionComparisonMaps actN L baseComparison model) : Prop where
  unit : HodgeAtoms.UnitClauseFor (A := actN) model.functor compare.domain.functor
    (TACT) (TSND) TSEC(true) (HodgeAtoms.sectionSigma true) (HodgeAtoms.scalarEta L)
    compare.action compare.actedOn
  zero : HodgeAtoms.ZeroClauseFor (A := actN) model.functor compare.domain.functor
    (TACT) (TSND) TSEC(false) (HodgeAtoms.sectionSigma false) baseComparison
    (Pseudofunctor.CoGrothendieck.map (scalarZeroSection L))
    (Pseudofunctor.CoGrothendieck.map (totalStackProj Pic))
    (HodgeAtoms.scalarZeta L) compare.action compare.actedOn compare.zero compare.projection

end HodgeAtoms.Stack
