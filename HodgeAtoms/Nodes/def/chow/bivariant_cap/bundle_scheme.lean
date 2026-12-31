module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Composition
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_projection_representable_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- The total space of a vector bundle over the stack of a scheme is the stack of a scheme. -/
theorem exists_scheme_bundleTotalSpace {F : StackOver S₀} (hF : IsSeparatedDMFiniteType F) {d : ℕ}
    {E : StackFiniteLocallyFreeModule F.X} (V : AlgebraicVectorBundleTotalSpaceZeroSection F.X hF.1 d E)
    (X : Over S₀) (e : StackOver.Hom (schemeOverStack X) F) (he : e.left.IsFiberwiseEquiv) :
    ∃ (U : Over S₀) (e' : StackOver.Hom (schemeOverStack U) (bundleTotalSpace hF.1 V)), e'.left.IsFiberwiseEquiv := by
  obtain ⟨R, hR⟩ := (bundleProjection_representableAffine F hF d E V).2.2 X.left e.left
  let U : Scheme.{0} := hR.rep.pullback (𝟙 (yoneda.obj X.left))
  have hpb := hR.rep.isPullback (𝟙 (yoneda.obj X.left))
  have : IsIso (hR.rep.fst (𝟙 (yoneda.obj X.left))) := hpb.isIso_fst_of_isIso
  let i : U ⟶ X.left := yoneda.preimage ((asIso (hR.rep.fst (𝟙 (yoneda.obj X.left)))).hom ≫ R.toBase)
  have hsq := spaceRep_isTwoCartesian V.proj e.left R (asIso (hR.rep.fst (𝟙 (yoneda.obj X.left))))
  have hk := isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hsq he
  obtain ⟨s⟩ := nonempty_iso_of_isTwoCartesian hsq
  let I : StackOver.Hom (schemeOverStack (Over.mk (i ≫ X.hom))) (schemeOverStack X) :=
    schemeOverStackMap (Over.homMk i rfl)
  have hI : I.left = schemeStackMap i := schemeOverStackMap_left _
  obtain ⟨k, hk'⟩ := exists_over_hom (N₁ := schemeOverStack (Over.mk (i ≫ X.hom)))
    (bundleProj hF.1 V) I e _ ⟨by rw [hI]; exact s⟩
  exact ⟨Over.mk (i ≫ X.hom), k, hk' ▸ hk⟩

end HodgeAtoms.Stack
