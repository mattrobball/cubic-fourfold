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
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- A scheme presentation of the ambient stack induces a presentation of the total
deformation by the scheme deformation of the pulled back centre. The new presentation
respects both the projection and the parameter. -/
theorem bivariantDeformationChart {F Z : StackOver S₀} {w : StackOver.Hom F Z}
    (D : StackDeformationSpace w) (X : Over S₀)
    (e : StackOver.Hom (schemeOverStack X) Z) (he : e.left.IsFiberwiseEquiv) :
    ∃ (U : Scheme.{0}) (i : U ⟶ X.left) (j : StackInGroupoids.Hom (schemeStack U) F.X),
      AlgebraicGeometry.IsClosedImmersion i ∧ IsTwoCartesian j (schemeStackMap i) w.left e.left ∧
      let d := Scheme.IdealSheafData.deformationSpace i.ker
      let π := d.hom ≫ (𝔸(PUnit.{1}; X.left) ↘ X.left)
      ∃ a : StackOver.Hom (schemeOverStack (Over.mk (π ≫ X.hom))) D.total,
        a.left.IsFiberwiseEquiv ∧ IsTwoCartesian a.left (schemeStackMap π) D.projection.left e.left ∧
        a.left.vcomp D.parameter = schemeStackMap (d.hom ≫ AffineSpace.map PUnit.{1} X.hom) := by
  obtain ⟨U, i, j, hi, hj⟩ := exists_scheme_closed_chart w.left D.centreClosed e.left
  obtain ⟨a, ha, hp⟩ := D.chart X e (isRepresentableEtale_of_isFiberwiseEquiv e.left he) U i j hj
  let d := Scheme.IdealSheafData.deformationSpace i.ker
  let π := d.hom ≫ (𝔸(PUnit.{1}; X.left) ↘ X.left)
  let v : Over.mk (π ≫ X.hom) ⟶ X := Over.homMk π rfl
  obtain ⟨b, hb⟩ := exists_over_hom D.projection (schemeOverStackMap v) e a
    ⟨(nonempty_iso_of_isTwoCartesian ha).some ≪≫
      eqToIso (congrArg (fun k : StackInGroupoids.Hom (schemeStack d.left) (schemeStack X.left) =>
        k.vcomp e.left) (schemeOverStackMap_left v).symm)⟩
  refine ⟨U, i, j, hi, hj, b, ?_⟩
  rw [hb]
  exact ⟨isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom ha he, ha, hp⟩

end HodgeAtoms.Stack
