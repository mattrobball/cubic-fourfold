module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_shared
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_mul_stage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_zero
public noncomputable section
open CategoryTheory Bicategory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

open Pseudofunctor.CoGrothendieck (map ι)
open scoped Pseudofunctor.StrongTrans
variable (A : PointedContractingA1Action X Z π pX)
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {h : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget F).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf S)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, h⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (M : Z.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (ca : IntrinsicConeActionComparisonMaps A L E M)

set_option backward.isDefEq.respectTransparency false in
/-- The flattened action comparison satisfies the four linear Picard laws. -/
theorem chartNativeTargetLaws (hu : intrinsicConeScalarUnitZeroComparison ca)
    (hm : intrinsicConeScalarMulComparison ca) :
    let n := M.functor ⋙ totalStackComparison P
    let R := map (scalarZeroSection L) ⋙ totalStackComparison P
    let hn : ∀ z, (n.obj z).base ≅ E.obj ((map π).obj z) := fun z => ca.projection.symm.app z
    let c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩ :=
      fun z => (totalStackComparison P).mapIso (ca.zero.app ((map π).obj z)) ≪≫ R.mapIso (hn z).symm
    let s := fun (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)) =>
      let a := intrinsicConeActionCompareAt ca z.base r z.fiber
      (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf S)).obj.map
        ((totalStackComparison P).map a.projection.hom).base.base.op a.point.fiber.fst.1.as
    let c := fun (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)) =>
      (chartNativeScaleData L (intrinsicConeActionCompareAt ca z.base r z.fiber)).choose
    normalGlobalScalarCoherence A L n s c c₀ ∧ normalGlobalScalarUnitMulCoherence A L n s c := by
  intro n R hn c₀ s c
  constructor
  · refine (normalGlobalScalarCoherence_iff A L n s c c₀).mpr ⟨?_, ?_⟩
    · exact fun z => chartNativeZeroClause ca hu z
    · exact fun f r => chartNativeScaleRestrict ca f r
  · refine chartNativeUnitMulOfPoint A (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf S)).obj L M.functor (totalStackComparison P) s c ?_ ?_
    · exact fun z => chartNativeUnitClause ca hu z
    · intro z r t
      have hh := chartNativeMulTransport (L := L)
        (intrinsicConeActionCompareAt ca z.base t z.fiber)
        (intrinsicConeActionCompareAt ca z.base (r*t) z.fiber)
        (intrinsicConeActionCompareAt ca z.base r ((A.m z.base t).obj z.fiber))
        (M.functor.map ((ι Z.toSchPseudofunctor z.base).map ((A.assocIso z.base r t).hom.app z.fiber)))
        z.base r (s z r) (intrinsicConeScalarMul_clauseAt ca hm z.base z.fiber r t)
        (chartNativeMulValue ca z r t)
      exact hh

end HodgeAtoms.Stack
