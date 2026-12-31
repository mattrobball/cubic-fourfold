module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_projection_representable_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bundle_total_map_of_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_complement
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- In a base change of a vector bundle projection, the inverse image of a scheme complement is a scheme. -/
theorem schemeOpenSum_pull {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B)
    {w : ℕ} {E : StackFiniteLocallyFreeModule B.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w E)
    {W X : StackOver S₀} (p : StackOver.Hom W X) (q : StackOver.Hom W (bundleTotalSpace hB.1 V))
    (f : StackOver.Hom X B) (hc : IsTwoCartesian p.left q.left f.left (bundleProj hB.1 V).left)
    (Z : ClosedSubstack X.X) (U : Over S₀)
    (e : StackOver.Hom (schemeOverStack U) (Z.openComplement X).1) (he : e.left.IsFiberwiseEquiv) :
    ∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) ((Z.inverseImage p.left).openComplement W).1),
      e.left.IsFiberwiseEquiv := by
  let Z' := Z.inverseImage p.left
  obtain ⟨r, hr⟩ := exists_openComplement_isTwoCartesian W X p Z Z'
    (fun T x => Z.mem_inverseImage_iff p.left ⟨op T⟩ x)
  let u := cmp((Z.openComplement X).2,f;(Z.openComplement X).1,B)
  let v := cmp((Z'.openComplement W).2,q;(Z'.openComplement W).1,(bundleTotalSpace hB.1 V))
  have ht : IsTwoCartesian r.left v.left u.left (bundleProj hB.1 V).left :=
    isTwoCartesian_paste_top hr hc
  let a := cmp(e,u;(schemeOverStack U),B)
  obtain ⟨R, hR⟩ := (bundleProjection_representableAffine B hB w E V).2.2 U.left a.left
  let L : Scheme.{0} := hR.rep.pullback (𝟙 (yoneda.obj U.left))
  have hpb := hR.rep.isPullback (𝟙 (yoneda.obj U.left))
  have : IsIso (hR.rep.fst (𝟙 (yoneda.obj U.left))) := hpb.isIso_fst_of_isIso
  let i : L ⟶ U.left := yoneda.preimage ((asIso (hR.rep.fst (𝟙 (yoneda.obj U.left)))).hom ≫ R.toBase)
  have hsq := spaceRep_isTwoCartesian V.proj a.left R (asIso (hR.rep.fst (𝟙 (yoneda.obj U.left))))
  let I : StackOver.Hom (schemeOverStack (Over.mk (i ≫ U.hom))) (schemeOverStack U) :=
    schemeOverStackMap (Over.homMk i rfl)
  have hI : I.left = schemeStackMap i := schemeOverStackMap_left _
  have hs := isTwoCartesian_postcomp_left_of_equiv (e := e.left) (bot' := u.left) hsq
    (fun T => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he T.as.unop) rfl
  let j := cmp(I,e;(schemeOverStack (Over.mk (i ≫ U.hom))),(Z.openComplement X).1)
  have hj : j.left = (schemeStackMap i).vcomp e.left := by
    change I.left.vcomp e.left = _
    rw [hI]
  obtain ⟨k, hk, -⟩ := exists_equiv_over_of_isTwoCartesian _ j v.left r
    (by rw [hj]; exact hs) (isTwoCartesian_swap ht)
  exact ⟨_, k, hk⟩

end HodgeAtoms.Stack
