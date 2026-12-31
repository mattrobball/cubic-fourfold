module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_tower
public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_projection_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public section
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Both structure maps of an embedding chart are induced by one map from its ambient scheme to the base. -/
theorem bigJFixed_chart_bases {S : Scheme.{0}} {X A : StackOver S} (p : StackOver.Hom X A)
    (C : RelativeConeEmbeddingChart p.left) :
    ∃ a : C.P ⟶ S, C.toTarget.vcomp A.toBase = schemeStackMap a ∧
      C.toSource.vcomp X.toBase = schemeStackMap (C.i ≫ a) := by
  obtain ⟨a, ha⟩ := exists_schemeStackMap_eq_vcomp A.toBase C.toTarget
  refine ⟨a, ha.symm, ?_⟩
  have hpw : p.left.vcomp A.toBase = X.toBase := p.w
  have hC := C.overTarget.symm
  calc C.toSource.vcomp X.toBase
      = C.toSource.vcomp (p.left.vcomp A.toBase) :=
        congrArg (Pseudofunctor.StrongTrans.vcomp C.toSource) hpw.symm
    _ = (C.toSource.vcomp p.left).vcomp A.toBase :=
        (strongTrans_vcomp_assoc C.toSource p.left A.toBase).symm
    _ = ((schemeStackMap C.i).vcomp C.toTarget).vcomp A.toBase :=
        hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso hC A.toBase)
    _ = (schemeStackMap C.i).vcomp (C.toTarget.vcomp A.toBase) :=
        strongTrans_vcomp_assoc (schemeStackMap C.i) C.toTarget A.toBase
    _ = (schemeStackMap C.i).vcomp (schemeStackMap a) :=
        congrArg (Pseudofunctor.StrongTrans.vcomp (schemeStackMap C.i)) ha.symm
    _ = schemeStackMap (C.i ≫ a) := (schemeStackMap_comp_eq C.i a).symm

end HodgeAtoms
