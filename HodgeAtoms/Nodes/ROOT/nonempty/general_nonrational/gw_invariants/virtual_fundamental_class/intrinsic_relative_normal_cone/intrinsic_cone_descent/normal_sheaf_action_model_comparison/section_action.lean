module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_presentation


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_action_general
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

open Pseudofunctor.CoGrothendieck (map)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem normalModuleAction {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck) [E.IsEquivalence]
    (hE : E ⋙ Pseudofunctor.CoGrothendieck.forget Fbig ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (R : (N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck) → Prop) :
    NormalSectionData act L E R →
    ∃ (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
      (C : IntrinsicConeActionComparisonMaps act L E m),
        intrinsicConeScalarUnitZeroComparison C ∧ intrinsicConeScalarMulComparison C ∧ R m := by
  intro H
  refine H.witnesses.elim fun m hm => ?_
  refine hm.elim fun h hs => ?_
  refine ⟨m, ?_⟩
  exact hs.elim fun s hc => hc.elim fun c hz => hz.elim fun z0 hz' => hz'.elim fun zero hdata =>
    (@normalSmallIntrinsicComparison Base X N p π act Fbig P J hR L E _ hE m h
      s c z0 zero hdata.1 hdata.2.1 hdata.2.2.1 hdata.2.2.2.1).elim fun C hC =>
        ⟨C, hC.1, hC.2, hdata.2.2.2.2⟩

end HodgeAtoms.Stack
