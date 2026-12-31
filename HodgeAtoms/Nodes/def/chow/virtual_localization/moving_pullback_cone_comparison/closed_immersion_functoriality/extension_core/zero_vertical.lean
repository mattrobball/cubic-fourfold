module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_conormal
public import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_geometry
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_natural
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_sum
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_intersection
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_joint
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.conormal_cover_descent
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
variable {W M : StackInGroupoids.{u}} {hM : IsDeligneMumford M}
  {r : ℕ} {Q : StackFiniteLocallyFreeModule M} {N : StackFiniteLocallyFreeModule W}
  (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM r Q)
  (w : StackInGroupoids.Hom W M)

set_option backward.isDefEq.respectTransparency false
theorem coneSpecialization_zeroVerticalNatural
    (z : StackInGroupoids.Hom W D.total)
    (ξ : StackConormalSurjection D.zero Q) (hzero : Stack.IsClosedImmersion D.zero)
    (m : ∀ A : ClosedBaseChangeChart z, (map D.zero).obj ((map w).obj A.u) ⟶ schemePointObject A.t)
    (f : ∀ A : ClosedBaseChangeChart z, IsRepresentableWith (HoldsViaSome @Smooth) A.t →
      ((Q.pullback ((map w).obj A.u)).dual.obj ⟶ A.immersion.conormal.obj))
      (hf : ∀ (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
         (C : ClosedBaseChangeChart D.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
        (a : (map w).obj A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t)
        (_ : (map D.zero).map a ≫ C.arrow = m A ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ C.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans Q a)).hom ≫
          f A hA =
          (Scheme.Modules.pullback a.base).map (ξ.map C hC) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq)
    (hb : ∀ A : ClosedBaseChangeChart z, A.immersion = (m A).base)
    (hn : ∀ (A' A : ClosedBaseChangeChart z) (a : A'.u ⟶ A.u)
      (b : schemePointObject A'.t ⟶ schemePointObject A.t),
      (map z).map a ≫ A.arrow = A'.arrow ≫ b →
      (map D.zero).map ((map w).map a) ≫ m A = m A' ≫ b) :
    let E := stackFiniteLocallyFree_pullback w Q
    ∀ (A' A : ClosedBaseChangeChart z)
      (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t)
      (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a : A'.u ⟶ A.u) (b : schemePointObject A'.t ⟶ schemePointObject A.t),
      (map z).map a ≫ A.arrow = A'.arrow ≫ b →
      ∀ sq : IsPullback A'.immersion a.base b.base A.immersion,
      (Scheme.Modules.pullback a.base).map (f A hA) ≫ conormalCartesianMap sq =
      (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans E a)).hom ≫ f A' hA' := by
    intro E
    intro A' A hA' hA a b h sq
    unfold E
    rw [stackFiniteLocallyFree_trans_pullback]
    exact coneSpecialization_zeroNatural hzero ξ A.t A'.t hA (m A) (m A') _ _
      (hb A) (hf A hA) (hf A' hA') ((map w).map a) b (hn A' A a b h) sq
end HodgeAtoms
