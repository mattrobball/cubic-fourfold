module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_zero.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_mul.api
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι cartesianLift)
namespace HodgeAtoms.Stack


theorem normalScalarPostcompose {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    {πN : StackInGroupoids.Hom N X}
    (actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic)
    (L' : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic')
    (G : PicardStackMorphism Pic Pic'
      (fun z => L.monoidal z.as.unop) (fun z => L'.monoidal z.as.unop)
      (fun z => L.symmetric z.as.unop) (fun z => L'.symmetric z.as.unop)
      (fun f => L.restrictionMonoidal f) (fun f => L'.restrictionMonoidal f))
    (k : PicardStackScalarCompatibility L L' G)
    (hG : (map (totalStackMorphism G.toStrongTrans)).IsEquivalence)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck)
    (C : IntrinsicConeActionComparisonMaps actN L E m)
    (h1 : intrinsicConeScalarUnitZeroComparison C) (hm : intrinsicConeScalarMulComparison C) :
    ∃ C' : IntrinsicConeActionComparisonMaps actN L' E
        (m.trans (map (totalStackMorphism G.toStrongTrans)).asEquivalence),
      intrinsicConeScalarUnitZeroComparison C' ∧ intrinsicConeScalarMulComparison C' := by
  have hD := normalPostDomain G.toStrongTrans hG
  exact ⟨normalPostMaps actN L L' G k hG E m C hD,
    ⟨normalPostUnit actN L L' G k hG E m C hD h1,
     normalPostZero actN L L' G k hG E m C hD h1⟩,
    normalPostMul actN L L' G k hG E m C hD hm⟩

end HodgeAtoms.Stack
