module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.pullback_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.zariski_lifted_module_direct_image_ring_map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_square_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Compatibility of chart pullback section maps on a commuting square of schemes
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

/-- Two descriptions of the same morphism into a direct image, along schemes in a
commuting square, give the same map on Zariski sections. -/
theorem chartMateSection_square {X Y Z B : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (b : B ⟶ X) (l : Z ⟶ B)
    (sq : g ≫ f = l ≫ b)
    (P : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))
    (R : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))
    (S : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing B)))
    (mf : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap f)
      (SDM X) (SDM Y))).obj Q)
    (mg : Q ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (SDM Y) (SDM Z))).obj R)
    (mb : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap b)
      (SDM X) (SDM B))).obj S)
    (ml : S ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap l)
      (SDM B) (SDM Z))).obj R)
    (h : HEq
      (mateComposite (inducedEtaleRingedToposMorphism (schemeStackMap f) (SDM X) (SDM Y))
        (inducedEtaleRingedToposMorphism (schemeStackMap g) (SDM Y) (SDM Z))
        (inducedEtaleRingedToposMorphism (schemeStackMap (g ≫ f)) (SDM X) (SDM Z))
        ((etaleRingedToposTwoCellIso (SDM X) (SDM Z) (eqToIso (schemeStackMap_comp_eq g f))).trans
          (etaleRingedToposCompositionIso (schemeStackMap f) (schemeStackMap g)
            (SDM X) (SDM Y) (SDM Z))) mf mg)
      (mateComposite (inducedEtaleRingedToposMorphism (schemeStackMap b) (SDM X) (SDM B))
        (inducedEtaleRingedToposMorphism (schemeStackMap l) (SDM B) (SDM Z))
        (inducedEtaleRingedToposMorphism (schemeStackMap (l ≫ b)) (SDM X) (SDM Z))
        ((etaleRingedToposTwoCellIso (SDM X) (SDM Z) (eqToIso (schemeStackMap_comp_eq l b))).trans
          (etaleRingedToposCompositionIso (schemeStackMap b) (schemeStackMap l)
            (SDM X) (SDM B) (SDM Z))) mb ml))
    (W : X.Opens)
    (x : (schemeEtaleZariskiModulePresheaf X P).obj (op W)) :
    HEq (chartMateSection g mg ((Opens.map f.base).obj W)
        (chartMateSection f mf W x))
      (chartMateSection l ml ((Opens.map b.base).obj W)
        (chartMateSection b mb W x)) := by
  let m1 :=
    mateComposite (inducedEtaleRingedToposMorphism (schemeStackMap f) (SDM X) (SDM Y))
      (inducedEtaleRingedToposMorphism (schemeStackMap g) (SDM Y) (SDM Z))
      (inducedEtaleRingedToposMorphism (schemeStackMap (g ≫ f)) (SDM X) (SDM Z))
      ((etaleRingedToposTwoCellIso (SDM X) (SDM Z) (eqToIso (schemeStackMap_comp_eq g f))).trans
        (etaleRingedToposCompositionIso (schemeStackMap f) (schemeStackMap g)
          (SDM X) (SDM Y) (SDM Z))) mf mg
  let m2 :=
    mateComposite (inducedEtaleRingedToposMorphism (schemeStackMap b) (SDM X) (SDM B))
      (inducedEtaleRingedToposMorphism (schemeStackMap l) (SDM B) (SDM Z))
      (inducedEtaleRingedToposMorphism (schemeStackMap (l ≫ b)) (SDM X) (SDM Z))
      ((etaleRingedToposTwoCellIso (SDM X) (SDM Z) (eqToIso (schemeStackMap_comp_eq l b))).trans
        (etaleRingedToposCompositionIso (schemeStackMap b) (schemeStackMap l)
          (SDM X) (SDM B) (SDM Z))) mb ml
  have hleft := chartMateSection_comp f g P Q R mf mg m1 rfl W x
  have hright := chartMateSection_comp b l P S R mb ml m2 rfl W x
  have h12 : HEq m1 m2 := h
  have hsquare : HEq (chartMateSection (g ≫ f) m1 W x)
      (chartMateSection (l ≫ b) m2 W x) := by
    have helper : ∀ {Z' X' : Scheme.{u}}
        {P' : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X'))}
        {R' : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z'))}
        (u v : Z' ⟶ X') (hv : u = v)
        (mu : P' ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap u)
          (SDM X') (SDM Z'))).obj R')
        (mv : P' ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap v)
          (SDM X') (SDM Z'))).obj R')
        (hmu : HEq mu mv) (W' : X'.Opens)
        (x' : (schemeEtaleZariskiModulePresheaf X' P').obj (op W')),
        HEq (chartMateSection u mu W' x') (chartMateSection v mv W' x') := by
      intro Z' X' P' R' u v hv mu mv hmu W' x'
      subst v
      have hmu' : mu = mv := eq_of_heq hmu
      subst mv
      exact HEq.rfl
    exact helper (g ≫ f) (l ≫ b) sq m1 m2 h12 W x
  exact (heq_of_eq hleft).trans (hsquare.trans (heq_of_eq hright.symm))

end HodgeAtoms.Stack

