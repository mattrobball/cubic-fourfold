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
theorem coneSpecialization_zeroHorizontalNatural
    (hw : Stack.IsClosedImmersion w)
    (ν : StackConormalSurjection w N)
    (z : StackInGroupoids.Hom W D.total)
    (hproj : IsRepresentableWith (HoldsViaSome @Smooth) D.proj)
    (n : ∀ A : ClosedBaseChangeChart z, (map w).obj A.u ⟶ (map D.proj).obj (schemePointObject A.t))
    (g : ∀ A : ClosedBaseChangeChart z, IsRepresentableWith (HoldsViaSome @Smooth) A.t →
      ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
      (hg : ∀ (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
         (B : ClosedBaseChangeChart w) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (a : A.u ⟶ B.u) (b : (map D.proj).obj (schemePointObject A.t) ⟶ schemePointObject B.t)
        (_ : (map w).map a ≫ B.arrow = n A ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ B.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫
          g A hA =
          (Scheme.Modules.pullback a.base).map (ν.map B hB) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq)
    (hb : ∀ A : ClosedBaseChangeChart z, A.immersion = (n A).base)
    (hn : ∀ (A' A : ClosedBaseChangeChart z) (a : A'.u ⟶ A.u)
      (b : schemePointObject A'.t ⟶ schemePointObject A.t),
      (map z).map a ≫ A.arrow = A'.arrow ≫ b →
      (map w).map a ≫ n A = n A' ≫ (map D.proj).map b) :
    let F := stackFiniteLocallyFree_pullback (𝟙 W.toSchPseudofunctor) N
    ∀ (A' A : ClosedBaseChangeChart z)
      (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t)
      (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a : A'.u ⟶ A.u) (b : schemePointObject A'.t ⟶ schemePointObject A.t),
      (map z).map a ≫ A.arrow = A'.arrow ≫ b →
      ∀ sq : IsPullback A'.immersion a.base b.base A.immersion,
      (Scheme.Modules.pullback a.base).map (g A hA) ≫ conormalCartesianMap sq =
      (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans F a)).hom ≫ g A' hA' := by
    intro F
    have smooth (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) := compositionRepresentableSmooth _ _ hA hproj
    intro A' A hA' hA a b h sq
    unfold F
    have ha : stackFiniteLocallyFree_trans N ((map (𝟙 W.toSchPseudofunctor)).map a) = stackFiniteLocallyFree_trans N a :=
      (stackFiniteLocallyFree_trans_congr N (Pseudofunctor.CoGrothendieck.map_id_map a)).trans (Iso.refl_trans _)
    rw [stackFiniteLocallyFree_trans_pullback, ha]
    exact coneSpecialization_zeroNatural hw ν (A.t.vcomp D.proj) (A'.t.vcomp D.proj)
      (smooth A hA) (n A) (n A') _ _ (hb A) (hg A hA) (hg A' hA') a
      ((map D.proj).map b) (hn A' A a b h) sq
end HodgeAtoms
