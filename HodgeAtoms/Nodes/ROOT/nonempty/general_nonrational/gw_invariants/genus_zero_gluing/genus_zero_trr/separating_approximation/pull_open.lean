module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bundle_total_map_of_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_complement
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares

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

/-- The pullback to `M` of a scheme part of a bundle on `B`. -/
theorem exists_pullback_open {B M : StackOver S₀} (hB : IsSeparatedDMFiniteType B) (hM : IsSeparatedDMFiniteType M)
    (g : StackOver.Hom M B) {w n : ℕ} {E : StackFiniteLocallyFreeModule B.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w E) (Z : ClosedSubstack (bundleTotalSpace hB.1 V).X)
    (hdim : IsFibreDimensionLE (closedBundleMap hB V Z) n) (U : Over S₀)
    (e : StackOver.Hom (schemeOverStack U) (Z.openComplement (bundleTotalSpace hB.1 V)).1)
    (he : e.left.IsFiberwiseEquiv) :
    ∃ (E' : StackFiniteLocallyFreeModule M.X) (V' : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 w E')
      (Z' : ClosedSubstack (bundleTotalSpace hM.1 V').X), IsFibreDimensionLE (closedBundleMap hM V' Z') n ∧
      ∃ e' : StackOver.Hom (StackOver.twoFibreProduct g cmp(e,(openBundleMap hB V Z);(schemeOverStack U),B))
          (Z'.openComplement (bundleTotalSpace hM.1 V')).1, e'.left.IsFiberwiseEquiv ∧
        Cell((StackOver.twoFibreProduct g cmp(e,(openBundleMap hB V Z);(schemeOverStack U),B)),M;
          e'.left.vcomp ((Z'.openComplement (bundleTotalSpace hM.1 V')).2.left.vcomp (bundleProj hM.1 V').left),
          (StackOver.twoFibreProductFst g cmp(e,(openBundleMap hB V Z);(schemeOverStack U),B)).left) := by
  obtain ⟨W, -⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec M.X hM.1 w
    (stackFiniteLocallyFree_pullback g.left E) (stackFiniteLocallyFree_pullback_rank g.left E w V.rank_eq)
  obtain ⟨f, hf, hcart, -⟩ := exists_bundleTotalMap_of_pullback hB.1 hM.1 g.left E V W
  obtain ⟨m, hm⟩ := exists_over_hom (bundleProj hB.1 V) (bundleProj hM.1 W) g f ⟨eqToIso hf⟩
  have hV : IsTwoCartesian m.left (bundleProj hM.1 W).left (bundleProj hB.1 V).left g.left := by
    rw [hm]
    exact hcart
  let Z' := Z.inverseImage m.left
  refine ⟨_, W, Z', ?_, ?_⟩
  · obtain ⟨r, ⟨hr⟩⟩ := cartier_inverseImage_isTwoCartesian m Z
    have hc : IsTwoCartesian r.left (closedBundleMap hM W Z').left (closedBundleMap hB V Z).left g.left := by
      rw [closedBundleMap_left, closedBundleMap_left]
      exact isTwoCartesian_paste_top (HodgeAtoms.isTwoCartesian_of_squareAt hr) hV
    apply (isFibreDimensionLE_iff _ _).mpr
    intro T t
    obtain ⟨L, v, a, hv, hn, ha⟩ := (isFibreDimensionLE_iff _ _).mp hdim T (t.vcomp g.left)
    obtain ⟨a', ha', -⟩ := exists_isTwoCartesian_of_paste hc (t := t) (Iso.refl _) ha
    exact ⟨L, v, a', hv, hn, ha'⟩
  · obtain ⟨r, hr⟩ := exists_openComplement_isTwoCartesian _ _ m Z Z'
      (fun T x => Z.mem_inverseImage_iff m.left ⟨op T⟩ x)
    have hc : IsTwoCartesian r.left (openBundleMap hM W Z').left (openBundleMap hB V Z).left g.left := by
      rw [openBundleMap_left, openBundleMap_left]
      exact isTwoCartesian_paste_top hr hV
    let u := cmp(e,(openBundleMap hB V Z);(schemeOverStack U),B)
    have ht := isTwoCartesian_postcomp_left_of_equiv (e := e.left)
      (bot' := (openBundleMap hB V Z).left) (twoFibreProduct_cartesian g u)
      (fun T => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he T.as.unop) rfl
    obtain ⟨e', he', ⟨i, hi⟩, -⟩ := exists_equiv_over_of_isTwoCartesian _
      (StackOver.twoFibreProductFst g u) r.left (openBundleMap hM W Z') (isTwoCartesian_swap ht) hc
    refine ⟨e', he', ?_⟩
    have hi' : Cell((StackOver.twoFibreProduct g u),M;
        e'.left.vcomp (openBundleMap hM W Z').left,(StackOver.twoFibreProductFst g u).left) :=
      ⟨Pseudofunctor.StrongTrans.isoMk (fun a => asIso (i.app a)) (fun h => i.naturality h)⟩
    rw [openBundleMap_left] at hi'
    exact hi'

end HodgeAtoms.Stack
