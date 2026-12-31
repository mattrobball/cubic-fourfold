module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
import HodgeAtoms.Nodes.«def».chow.vector_bundle_homotopy
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.affine_space_pair
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.chow_comp
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chow_transport

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K]

/-- Every rational Chow class on `Y × A¹` is the flat pullback of a class of `Y`. -/
theorem lineProduct_chow_surjective {Y : StackOver (Spec (CommRingCat.of K))}
    (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType (arrowHomotopyProdA1 (K := K) Y))
    (hf : IsFlatMorphismDMStacks (arrowHomotopyProdFst (K := K) Y).left)
    (hp : IsPureRelativeDimensionDMStacks (arrowHomotopyProdFst (K := K) Y).left 1) (k : ℤ) :
    Function.Surjective (rationalChowFlatPullback hP hY (arrowHomotopyProdFst (K := K) Y) hf 1 hp k) := by
  obtain ⟨E, bundle, eB, heBiv, heBcomp⟩ :=
    exists_affineProduct_equiv_trivialVectorBundle K 1 Y hY.1
  have hPaff : IsSeparatedDMFiniteType
      (StackOver.twoFibreProduct (toBaseHomL (affineSpaceStack K 1)) (toBaseHomL Y)) :=
    twoFibreProduct_dmFiniteType hY (baseStackL_dm K) (affineSpaceStack_dm K 1)
      (toBaseHomL Y) (toBaseHomL (affineSpaceStack K 1))
  have hV : IsSeparatedDMFiniteType (bundleTotalSpace hY.1 bundle) :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase Y hY 1 E bundle
  obtain ⟨hfV, hdV⟩ := bundleProjection_flatPureRelativeDimension_overBase Y hY 1 E bundle
  have bijπ : ∀ k, Function.Bijective
      (rationalChowFlatPullback hV hY (bundleProj hY.1 bundle) hfV 1 hdV k) :=
    fun k => rationalChowVectorBundleHomotopy Y hY 1 E bundle hV hfV hdV k
  obtain ⟨-, hfE, hdE⟩ := equiv_isProper_flat_pureDimensionZero hPaff hV eB heBiv
  have bijE : ∀ k, Function.Bijective (rationalChowFlatPullback hPaff hV eB hfE 0 hdE k) :=
    fun k => rationalChowFlatPullback_bijective_of_isFiberwiseEquiv hPaff hV eB heBiv hfE hdE k
  obtain ⟨hfC, hdC, hbijC⟩ := rationalChowFlatPullback_bijective_comp hPaff hV hY eB
    (bundleProj hY.1 bundle) hfE hfV 0 1 hdE hdV bijE bijπ
  obtain ⟨eS, heSiv, ⟨i1⟩⟩ := exists_prodA1_swap_affine (K := K) Y
  let fg : StackOver.Hom
      (StackOver.twoFibreProduct (toBaseHomL (affineSpaceStack K 1)) (toBaseHomL Y)) Y :=
    Over.homMk (eB.left ≫ (bundleProj hY.1 bundle).left)
      ((Category.assoc _ _ _).trans
        ((congrArg (fun t => eB.left ≫ t) (Over.w (bundleProj hY.1 bundle))).trans
          (Over.w eB)))
  have i : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (eS.left.vcomp (arrowHomotopyProdFst (K := K) Y).left) fg.left :=
    i1.trans (eqToIso heBcomp.symm)
  obtain ⟨hW, hq, dq, hbijT⟩ := rationalChowFlatPullback_bijective_transport hPaff hY
    fg (arrowHomotopyProdFst (K := K) Y) (1 + 0) hfC hdC hbijC eS heSiv i
  exact (hbijT k).2

/-- For an integral closed substack `T` of `Y` of dimension `d` the closed substack `T × A¹` of `Y × A¹` is
flat over `A¹` of pure relative dimension `d`. -/
theorem lineProduct_integral_flat {Y : StackOver (Spec (CommRingCat.of K))}
    (T : IntegralSubstack.IntegralClosedSubstack Y) (d : ℕ)
    (hd : T.dimension = (d : WithBot ℕ∞)) :
    let V := T.W.inverseImage (arrowHomotopyProdFst (K := K) Y).left
    IsFlatMorphismDMStacks ((V.inclusionOver (arrowHomotopyProdA1 (K := K) Y)).left.vcomp
        (arrowHomotopyProdSnd (K := K) Y).left) ∧
      IsPureRelativeDimensionDMStacks ((V.inclusionOver (arrowHomotopyProdA1 (K := K) Y)).left.vcomp
        (arrowHomotopyProdSnd (K := K) Y).left) d := by
  classical
  dsimp only
  obtain ⟨hDM, -, -⟩ := closedSubstack_inherits_stack_properties Y T
  have hWflat : IsFlatMorphismDMStacks (T.W.toStackOver Y).toBase := by
    rw [← toBaseHomL_left]
    exact dmStack_toSpec_flatL (T.W.toStackOver Y) hDM
  have hWpure : IsPureRelativeDimensionDMStacks (T.W.toStackOver Y).toBase d := by
    rw [← toBaseHomL_left]
    exact dmStack_whole_toBaseHomL_isPureRelativeDimension Y T d hd
  let V := T.W.inverseImage (arrowHomotopyProdFst (K := K) Y).left
  let i := V.inclusionOver (arrowHomotopyProdA1 (K := K) Y)
  obtain ⟨r, ⟨hsqAt⟩⟩ :=
    cartier_inverseImage_isTwoCartesian (arrowHomotopyProdFst (K := K) Y) T.W
  let hsq1 : IsTwoCartesian r.left i.left (T.W.inclusionOver Y).left
      (arrowHomotopyProdFst (K := K) Y).left :=
    ⟨hsqAt.square, hsqAt.apex_eq, hsqAt.fst_heq, hsqAt.snd_heq⟩
  let hsq1T := isTwoCartesian_swap hsq1
  have hsq2 : IsTwoCartesian (arrowHomotopyProdFst (K := K) Y).left
      (arrowHomotopyProdSnd (K := K) Y).left Y.toBase
      (arrowHomotopyA1Stack (K := K)).toBase :=
    arrowHomotopyProd_isTwoCartesian Y
  let hsq2T := isTwoCartesian_swap hsq2
  have hbot : (T.W.toStackOver Y).toBase =
      (T.W.inclusionOver Y).left.vcomp Y.toBase :=
    (CategoryTheory.Over.w (T.W.inclusionOver Y)).symm
  have houter := isTwoCartesian_paste_left hsq2T hsq1T rfl hbot
  have houter' : IsTwoCartesian r.left
      (i.left.vcomp (arrowHomotopyProdSnd (K := K) Y).left)
      (T.W.toStackOver Y).toBase (arrowHomotopyA1Stack (K := K)).toBase :=
    isTwoCartesian_swap houter
  exact isFlat_and_pure_of_isTwoCartesian_left houter' hWflat hWpure

end HodgeAtoms.Stack
