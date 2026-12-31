module
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.space_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.two_fibre_product_fst_space_rep
public import HodgeAtoms.Nodes.def.stack_layer.space_representation_iso_over_point
public import HodgeAtoms.Nodes.def.stack_layer.space_rep_exists_of_source_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_twoFibreProductFst_proper_steps
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.scheme_chart_pair

import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.space_rep_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_family

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.homCategory

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option linter.style.haveILetI false

universe u

theorem nodalChart_spaceRep_overBase
    {X M : StackInGroupoids.{0}} (f : StackInGroupoids.Hom X M)
    (U : NodalSchemeChart f) {B0 : Scheme.{0}} (g' : StackInGroupoids.Hom (schemeStack B0) M)
    (e : U.base ⟶ B0)
    (cell : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory
      U.toBase ((HodgeAtoms.schemeStackMap e).vcomp g')) :
    ∃ (R : SpaceRep (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g')
        (HodgeAtoms.schemeStackMap e)),
      ∃ eC : R.space ≅ yoneda.obj U.curve, R.toBase = eC.hom ≫ yoneda.map U.family := by
  classical
  obtain ⟨R0, e0, h0⟩ := nodalChart_family_representation f U
  obtain ⟨R', eR', hR'⟩ := spaceRep_of_modification M.isGroupoid cell.inv.as R0
  obtain ⟨R_fst, hspace, hfst⟩ :=
    spaceRep_twoFiberProduct_fst (f' := g') (w := f)
      (t := HodgeAtoms.schemeStackMap e) R'
  let A₁ := twoFibreProductStack g' f
  let A₂ := twoFibreProductStack f g'
  let P₁ := TauCeti.Stack.twoFiberProduct.{1, 0} g' f
  let P₂ := TauCeti.Stack.twoFiberProduct.{1, 0} f g'
  let eA : StackInGroupoids.Hom A₁ A₂ := TauCeti.Stack.twoFiberProduct.swap.{1, 0} g' f
  let eA' : StackInGroupoids.Hom A₂ A₁ := TauCeti.Stack.twoFiberProduct.swap.{1, 0} f g'
  have ηAA' : Pseudofunctor.StrongTrans.Modification (eA.vcomp eA')
      (Pseudofunctor.StrongTrans.id P₁) :=
    (Classical.choice (dmStacks_twoFiberProduct_swap_comp_swap g' f)).hom.as
  have ηA'A : Pseudofunctor.StrongTrans.Modification (eA'.vcomp eA)
      (Pseudofunctor.StrongTrans.id P₂) :=
    (Classical.choice (dmStacks_twoFiberProduct_swap_comp_swap f g')).hom.as
  have ηComm : Pseudofunctor.StrongTrans.Modification
      (eA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g'))
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} g' f) :=
    (TauCeti.Stack.twoFiberProduct.swapCompSnd.{1, 0} g' f).hom.as
  obtain ⟨R_snd, eRsnd, hsnd⟩ := SpaceRep.exists_of_sourceEquiv
    (f₁ := TauCeti.Stack.twoFiberProduct.fst.{1, 0} g' f)
    (f₂ := TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g')
    eA eA' ηAA' ηA'A ηComm R_fst
  refine ⟨R_snd, eRsnd ≪≫ eqToIso hspace ≪≫ eR' ≪≫ e0, ?_⟩
  rw [hsnd, hfst, hR', h0]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]

end HodgeAtoms.Stack
