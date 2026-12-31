module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.point_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.module_pullback_point_value_iso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


universe u


set_option profiler true in
/-- The stack identity comparison pulls every section back at a single
point of the chart, obtained from the identity isomorphism of topoi. -/
theorem dmIdentityPullback_point {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M : DifferentialStackModules X) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let J := etaleTopology X.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism
      (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX
    ∃ q : (φ.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op V),
      ∀ x : M.val.obj (op V), (dmModulePullbackIdIso hX M).hom.val.app (op V) x =
        modulePullbackPointValue φ M q x := by
  intro J φ
  let R := structureSheafCommRing X.toSchPseudofunctor
  let E := etaleRingedToposIdentityIso X hX
  let Y := (presheafToSheaf J (Type (u+1))).obj (yoneda.obj V)
  let z := ((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)
  let q := (E.toGeometricIso.alpha.inv.app Y).hom.app (op V) z
  refine ⟨q, fun x => ?_⟩
  have hz : (E.toGeometricIso.alpha.hom.app Y).hom.app (op V) q = z :=
    congrArg (fun k => k.hom.app (op V) z) (E.toGeometricIso.alpha.app Y).inv_hom_id
  have h₁ := modulePullbackPointValue_twoIso_inv E M (V := V) (U := V) q x
  rw [hz] at h₁
  have hi := modulePullbackIdIso_inv_point R M V x
  have hh := congrArg (((modulePullbackTwoIso E).inv.app M).val.app (op V)) hi
  unfold dmModulePullbackIdIso
  rw [HodgeAtoms.etaleModuleIdIso_eq]
  exact hh.trans h₁

end HodgeAtoms.Stack
