module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_projection_smooth
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.separated_of_stack_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth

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

/-- The scheme part of a bundle over a smooth stack is smooth, separated and of finite type, and flat over the
stack. -/
theorem schemePart_properties {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B) {b : ℤ}
    (_ : SmoothAlgebraicStackOfDimension B b) {w : ℕ} {E : StackFiniteLocallyFreeModule B.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w E) (Z : ClosedSubstack (bundleTotalSpace hB.1 V).X)
    (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) (Z.openComplement (bundleTotalSpace hB.1 V)).1)
    (_ : e.left.IsFiberwiseEquiv) :
    IsRepresentableWith (HoldsViaSome @Smooth) (cmp(e,(openBundleMap hB V Z);(schemeOverStack U),B)).left ∧
    (Smooth U.hom ∧ IsSeparated U.hom ∧ QuasiCompact U.hom) ∧ IsSeparatedDMFiniteType (schemeOverStack U) ∧
      IsFlatMorphismDMStacks (cmp(e,(openBundleMap hB V Z);(schemeOverStack U),B)).left ∧
      IsPureRelativeDimensionDMStacks (cmp(e,(openBundleMap hB V Z);(schemeOverStack U),B)).left w := by
  rename_i sm he
  have hV := bundleTotalSpace_isSeparatedDMFiniteType_overBase B hB w E V
  have hp := bundleProjection_flatPureRelativeDimension_overBase B hB w E V
  obtain ⟨_, hO, _, hj, hjd, hopen, -⟩ := chowLocalizationSequence (bundleTotalSpace hB.1 V) Z hV
  let j := (Z.openComplement (bundleTotalSpace hB.1 V)).2
  obtain ⟨d, hd, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  have hU := isSeparatedDMFiniteType_of_isFiberwiseEquiv d hd hO
  have hπ : IsRepresentableWith (HoldsViaSome @Smooth) (openBundleMap hB V Z).left := by
    rw [openBundleMap_left]
    exact compositionRepresentableEtaleSmooth j.left (bundleProj hB.1 V).left
      (isRepresentableWith_etale_of_representableOpenImmersion hopen) (bundleProjection_smooth B hB w E V)
  have hq := IsRepresentableWith.precomp_fiberwiseEquiv e.left he (openBundleMap hB V Z).left hπ
  refine ⟨hq, ⟨qrrSchemeSmooth sm.1 sm.2.1 cmp(e,(openBundleMap hB V Z);(schemeOverStack U),B) hq,
    schemeStack_isSeparated_of_isSeparatedStack U hU.2.1,
    schemeStack_quasiCompact_of_isFiniteTypeStack U hU.2.2⟩, hU, ?_⟩
  have hjp := flat_and_pure_rel_dim_comp hO hV hB j (bundleProj hB.1 V)
    hj hp.1 0 w hjd hp.2
  have heq := equiv_isProper_flat_pureDimensionZero hU hO e he
  have hproj : IsFlatMorphismDMStacks (openBundleMap hB V Z).left ∧
      IsPureRelativeDimensionDMStacks (openBundleMap hB V Z).left w := by
    rw [openBundleMap_left]
    exact hjp
  exact flat_and_pure_rel_dim_comp hU hO hB e (openBundleMap hB V Z)
    heq.2.1 hproj.1 0 w heq.2.2 hproj.2

end HodgeAtoms.Stack
