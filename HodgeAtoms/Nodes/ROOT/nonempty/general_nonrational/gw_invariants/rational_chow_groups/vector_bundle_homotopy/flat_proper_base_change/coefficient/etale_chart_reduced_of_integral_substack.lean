module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_aux
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_stack_glue_objects
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_surj_rep_of_summands
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_surjective_geom_point_lift
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.AlgebraicGeometry.Limits

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A scheme with a representable étale chart to an integral closed substack
is reduced: glue the chart to an étale surjective atlas of the substack over
the coproduct scheme; the glued chart is representable étale and surjective,
so the coproduct scheme is reduced by the definition of an integral closed
substack, and coproduct summands are open. Step of
`flat_proper_atlas_fibre_generators_algebraic`. -/
@[blueprint "etale_chart_reduced_of_integral_substack"]
theorem etaleChartReducedOfIntegralSubstack {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (U : Scheme.{u})
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU) :
    IsReduced U := by
  classical
  obtain ⟨U_at, p_at, hp_et, hp_surj⟩ := W.etaleAtlas_exists
  -- The family consisting of `U` and the atlas `U_at`, and their charts to `W`.
  let Ufam : Bool → Scheme.{u} := fun b => cond b U_at U
  let qfam : ∀ i, (schemeStack (Ufam i)).toSchPseudofunctor.StrongTrans
      W.W.toStack.toSchPseudofunctor :=
    fun i => Bool.rec (motive := fun b =>
      (schemeStack (Ufam b)).toSchPseudofunctor.StrongTrans
        W.W.toStack.toSchPseudofunctor) aU p_at i
  have hEt_fam : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (qfam i) := by
    intro i
    cases i with
    | false => exact haU
    | true => exact hp_et
  -- Glue the points of the charts over the coproduct scheme.
  obtain ⟨x₀, hx₀⟩ := coproduct_glueObjects_of_stack W.W.toStack Ufam
    (fun i => (StackInGroupoids.yonedaEquiv (Ufam i) W.W.toStack).functor.obj (qfam i))
  let qσS : (schemeStack (∐ Ufam)).toSchPseudofunctor.StrongTrans
      W.W.toStack.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv (∐ Ufam) W.W.toStack).inverse.obj x₀
  have hcompat : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack (Ufam i)).toSchPseudofunctor)
      (G := W.W.toStack.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι Ufam i)) qσS)
      (qfam i)) := by
    intro i
    obtain ⟨i₁⟩ := eval_vcomp_schemeStackMap (Limits.Sigma.ι Ufam i) qσS
    obtain ⟨i₂⟩ := hx₀ i
    exact ⟨(StackInGroupoids.yonedaEquiv (Ufam i) W.W.toStack).fullyFaithfulFunctor.preimageIso
      (i₁ ≪≫ (W.W.toStack.toSchPseudofunctor.map
          (Limits.Sigma.ι Ufam i).op.toLoc).toFunctor.mapIso
        ((StackInGroupoids.yonedaEquiv (∐ Ufam) W.W.toStack).counitIso.app x₀) ≪≫ i₂)⟩
  have hEtσ : IsRepresentableWith (HoldsViaSome @Etale) qσS :=
    coproduct_etaleRep_of_summands W.W.toStack Ufam qfam qσS hcompat hEt_fam
  have hSurjσ : IsRepresentableWith (HoldsViaSome @Surjective) qσS := by
    refine coproduct_surjRep_of_summands W.W.toStack Ufam qfam qσS hcompat ?_ ?_
    · intro i
      obtain ⟨hC, hX, hrep⟩ := hEt_fam i
      refine ⟨hC, hX, fun T t => ?_⟩
      obtain ⟨R, hR⟩ := hrep T t
      obtain ⟨π, -⟩ := hR
      exact ⟨R, ⟨π, trivial⟩⟩
    · intro K' _ _ x
      -- Lift the geometric point `x` along the atlas `p_at`, which is representable
      -- étale and surjective.
      let t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K')))
          W.W.toStack :=
        (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K')) W.W.toStack).inverse.obj x
      obtain ⟨y, ⟨hy⟩⟩ := etaleSurjective_geomPointLift p_at hp_et hp_surj K' t
      let a : Spec (CommRingCat.of K') ⟶ U_at :=
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_at)
          (op (Spec (CommRingCat.of K')))
          ((StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
            (schemeStack U_at)).functor.obj y)
      have hEq : (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K') ⟶ U_at))
          from ⟨⟨a⟩⟩) =
          (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
            (schemeStack U_at)).functor.obj y :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_at)
          (op (Spec (CommRingCat.of K')))).symm_apply_apply _
      have e2 : ((p_at.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj
            ((StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
              (schemeStack U_at)).functor.obj y)) ≅ x :=
        (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
          W.W.toStack).functor.mapIso hy ≪≫
          (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
            W.W.toStack).counitIso.app x
      exact ⟨true, a, ⟨eqToIso (congrArg
        ((p_at.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj) hEq) ≪≫ e2⟩⟩
  have hredCop : IsReduced (∐ Ufam) :=
    W.etaleAtlases_reduced (∐ Ufam) qσS hEtσ hSurjσ
  haveI : IsReduced (∐ Ufam) := hredCop
  have hιP : IsOpenImmersion (Limits.Sigma.ι Ufam false) := by
    rw [← sigmaOpenCover_f Ufam false]
    exact (sigmaOpenCover Ufam).map_prop false
  haveI : IsOpenImmersion (Limits.Sigma.ι Ufam false) := hιP
  exact isReduced_of_isOpenImmersion (Limits.Sigma.ι Ufam false)

end HodgeAtoms.Stack
