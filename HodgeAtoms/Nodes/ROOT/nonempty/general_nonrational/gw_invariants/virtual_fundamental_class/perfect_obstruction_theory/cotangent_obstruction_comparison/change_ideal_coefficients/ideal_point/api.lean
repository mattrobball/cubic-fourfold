module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.point_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.module_pullback_point_value_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.identity.api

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
/-- On each étale chart the change-of-ideal map acts by the square-zero
coefficient map on the section pulled back at a point over that chart. -/
theorem squareZeroIdealChangeMap_eq_at_point
    {T T₁' T₂' : Scheme.{u}}
    {i₁ : T ⟶ T₁'} {i₂ : T ⟶ T₂'} (hi₁ : Thickening i₁) (hi₂ : Thickening i₂)
    {a' : T₁' ⟶ T₂'} (ha' : i₁ ≫ a' = i₂)
    (V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor) :
    let ha : 𝟙 T ≫ i₂ = i₁ ≫ a' := (Category.id_comp i₂).trans ha'.symm
    let J := etaleTopology (schemeStack T).toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 T)) (SDM T) (SDM T)
    ∃ p : (φ.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op V),
      ∀ x : (comparisonIdeal i₂).val.obj (op V),
        (squareZeroIdealChangeMap hi₁ hi₂ ha').val.app (op V) x =
          (squareZeroEtaleCoefficientMap hi₂ hi₁ ha).val.app (op V)
            (modulePullbackPointValue φ (comparisonIdeal i₂) p x) := by
  intro ha J φ
  have hT : IsDeligneMumford (schemeStack T) := SDM T
  let idCell : Cell(schemeStack T, schemeStack T;
      Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor,
      schemeStackMap (𝟙 T)) :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapId
      (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj T))).symm ≪≫
      eqToIso (congrArg algebraicSpaceStackMap (CategoryTheory.Functor.map_id AlgSpace.ofScheme T).symm)
  obtain ⟨q, hq⟩ := dmIdentityPullback_point hT (comparisonIdeal i₂) V
  let G := etaleRingedToposTwoCellIso hT hT idCell
  let Y := (presheafToSheaf J (Type (u+1))).obj (yoneda.obj V)
  let p := (G.toGeometricIso.alpha.hom.app Y).hom.app (op V) q
  refine ⟨p, fun x => ?_⟩
  have h₂ := modulePullbackPointValue_twoIso G (comparisonIdeal i₂) (V := V) (U := V) q x
  have eq := hq x
  have eq' := congrArg (((modulePullbackTwoIso G).hom.app (comparisonIdeal i₂)).val.app (op V)) eq
  have hTwo1 : dmModulePullbackTwoIso hT hT idCell (comparisonIdeal i₂) =
      (modulePullbackTwoIso G).app (comparisonIdeal i₂) := by
    unfold dmModulePullbackTwoIso
    rw [HodgeAtoms.etaleModuleTwoIso_eq]
  have hTwoHom1 : (dmModulePullbackTwoIso hT hT idCell (comparisonIdeal i₂)).hom =
      ((modulePullbackTwoIso G).hom.app (comparisonIdeal i₂)) := by
    rw [hTwo1]
    rfl
  have hsq0a : squareZeroIdealChangeMap hi₁ hi₂ ha' =
      (dmModulePullbackIdIso hT (comparisonIdeal i₂)).hom ≫
        (dmModulePullbackTwoIso hT hT idCell (comparisonIdeal i₂)).hom ≫
        squareZeroEtaleCoefficientMap hi₂ hi₁ ha := by
    unfold squareZeroIdealChangeMap
    rfl
  have compApplyV : ∀ {M₁ M₂ M₃ : Modules (schemeStack T)}
      (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (z : M₁.val.obj (op V)),
      (f ≫ g).val.app (op V) z = g.val.app (op V) (f.val.app (op V) z) := by
    intro M₁ M₂ M₃ f g z
    rw [SheafOfModules.comp_val, PresheafOfModules.comp_app]
    exact ModuleCat.comp_apply (f.val.app (op V)) (g.val.app (op V)) z
  change (squareZeroIdealChangeMap hi₁ hi₂ ha').val.app (op V) x =
    (squareZeroEtaleCoefficientMap hi₂ hi₁ ha).val.app (op V)
      (modulePullbackPointValue φ (comparisonIdeal i₂) p x)
  rw [hsq0a]
  rw [compApplyV, compApplyV]
  rw [hTwoHom1]
  exact congrArg ((squareZeroEtaleCoefficientMap hi₂ hi₁ ha).val.app (op V))
    (eq'.trans h₂)

end HodgeAtoms.Stack
