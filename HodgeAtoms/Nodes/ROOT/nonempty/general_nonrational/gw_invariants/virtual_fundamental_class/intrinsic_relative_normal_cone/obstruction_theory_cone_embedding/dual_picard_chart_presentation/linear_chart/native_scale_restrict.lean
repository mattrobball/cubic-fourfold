module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
variable {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π pX}
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {h : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget F).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf S)).obj)}
    {L : StructureSheafLinearPicardStack J ⟨_, h⟩ P}
    {E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck}
    {M : Z.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck}
    (ca : IntrinsicConeActionComparisonMaps A L E M)
set_option quotPrecheck false
set_option hygiene false in
local notation "RR" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf S)).obj
set_option hygiene false in
local notation "NT" => totalStackComparison P
set_option hygiene false in
local notation "val(" a ")" => (RR).map ((NT).map (a).projection.hom).base.base.op (a).point.fiber.fst.1.as
set_option hygiene false in
local notation "cmp(" a ")" => (chartNativeScaleData L a).choose

set_option backward.isDefEq.respectTransparency false in
/-- The comparison obtained by transporting the native scalar respects
restriction along every total arrow. -/
theorem chartNativeScaleRestrict {z w : Z.toSchPseudofunctor.CoGrothendieck}
    (f : z ⟶ w) (s : Γ(w.base, ⊤)) :
    let a := intrinsicConeActionCompareAt ca z.base (f.base.appTop s) z.fiber
    let b := intrinsicConeActionCompareAt ca w.base s w.fiber
    let n := M.functor ⋙ totalStackComparison P
    ∃ h : val(a) = (RR).map (n.map f).base.base.op val(b),
      n.map (normalActionScaledArrow A f s) ≫ cmp(b).hom = cmp(a).hom ≫
        normalPicardScaledArrowFrom L (n.map f) val(b) val(a) h := by
  rw [intrinsicConeActionCompareAt_eq, intrinsicConeActionCompareAt_eq]
  intro a b n
  obtain ⟨k, hp, ha⟩ := normalActionScaledArrow_eq A f s
  exact chartNativeScaleNatural L ca.actedOn ca.action k hp ha

end HodgeAtoms.Stack
