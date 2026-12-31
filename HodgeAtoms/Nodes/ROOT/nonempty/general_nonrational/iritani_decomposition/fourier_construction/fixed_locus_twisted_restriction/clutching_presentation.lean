module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_faith
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

public section
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

/-- Ordered clutching is representable and admits a relative cotangent
presentation over every smooth atlas of the uncut prestable base. -/
theorem bigJFixed_clutching_presentation (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (alg : IsAlgebraicStack D.X) :
    IsRepresentableWith (fun _ _ _ => True) γ.left ∧
    ∀ a : SmoothAtlas T.B.toSchPseudofunctor,
      ∃ P : RelativeDmCotangentPresentation γ.left, P.base = a := by
  have rep : IsRepresentableWith (fun _ _ _ => True) γ.left := by
    refine ⟨D.X.isGroupoid, T.B.isGroupoid, fun Z t => ?_⟩
    obtain ⟨R⟩ := spaceRep_test_of_faithful γ.left alg T.theory.hB
      (bigJFixed_clutching_faithful μ μ₁ μ₂ cart H) t
    exact ⟨R, trivial⟩
  refine ⟨rep, fun a => bigJFixed_middle_chart γ.left a ?_⟩
  exact isDeligneMumford_of_representable
    (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ.left a.map)
    (twoFibreProductSnd_isRepresentableWith γ.left a.map rep)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj a.U))

end HodgeAtoms.Stack
