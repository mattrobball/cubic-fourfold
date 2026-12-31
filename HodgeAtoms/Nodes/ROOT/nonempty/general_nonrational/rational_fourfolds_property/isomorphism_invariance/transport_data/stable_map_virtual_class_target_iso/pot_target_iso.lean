module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change_slice_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.degree_postcomp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.slice_data_with_extra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.universal_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.absolute_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_inv_left.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.pot_transport_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.universal_square_base_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_composite_test_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.etale_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_obstruction_amplitude_of_universal_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_deligne_mumford_of_fiberwiseEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_between_squares.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.pot_target_iso.square

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite AlgebraicGeometry
open MonoidalCategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] instCategoryDerivedCategory

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "BaseC" => Spec (CommRingCat.of ℂ)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Transport a fixed obstruction theory to a second universal square with a
Cartesian lift above a given equivalence over the base. -/
theorem stableMapRelativePOT_targetIso_on_lift
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over)) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y' n β'
    ∀ (l : StackInGroupoids.Hom M'.X M.X) (_ : l.vcomp M.toBase = M'.toBase)
      (_ : l.IsFiberwiseEquiv) (B C : StackInGroupoids.{0})
      (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B),
      (∀ Q : ∀ {D E : StackInGroupoids.{0}}, StackInGroupoids.Hom M'.X D →
          StackInGroupoids.Hom E D → Prop,
        Q (l.vcomp p) q → stableMapUniversalSquareWith Y' n β' (some Q)) →
      ∀ (D : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap ((n : ℤ) - 3) M p q
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q)
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q)
          (twoFibreProductComm p q) (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F))
    (_ :
    let π := TauCeti.Stack.twoFiberProduct.fst.{1,0} p q
    let π' := TauCeti.Stack.twoFiberProduct.fst.{1,0} (l.vcomp p) q
    let ρ := TauCeti.Stack.twoFiberProduct.snd.{1,0} p q
    let ρ' := TauCeti.Stack.twoFiberProduct.snd.{1,0} (l.vcomp p) q
    ∃ (c : TauCeti.Stack.twoFiberProduct.{0+1,0} (l.vcomp p) q ⟶
        TauCeti.Stack.twoFiberProduct.{0+1,0} p q)
      (sq : TwoCartesianSquareAt π l c π'),
      (∀ T, (c.app T).toFunctor.IsEquivalence) ∧ c ≫ ρ = ρ' ∧
      HEq ((Pseudofunctor.StrongTrans.associator π' l p).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (cartesianSquareCell sq).symm p ≪≫
        Pseudofunctor.StrongTrans.associator c π p ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) c (twoFibreProductComm.{0,1} p q) ≪≫
        (Pseudofunctor.StrongTrans.associator c ρ q).symm) (twoFibreProductComm.{0,1} (l.vcomp p) q) ∧
      IsUniversalStableMapTargetAbsoluteLift Y' n β' (l.vcomp p) q D.h
        (c.vcomp (D.F.vcomp (schemeStackMap e.hom)))),
      ∃ (D' : StableMapRelativePOTData (U := twoFibreProductStack (l.vcomp p) q)
          Y'.structureMap ((n : ℤ) - 3) M' (l.vcomp p) q
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (l.vcomp p) q)
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (l.vcomp p) q)
          (twoFibreProductComm (l.vcomp p) q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y' n β' (l.vcomp p) q h F)),
        D'.b = D.b ∧
        D.pot.IsBaseChangeCompatible D'.pot l (𝟙 B.toSchPseudofunctor)
          (Bicategory.rightUnitor (l ≫ p : M'.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)).symm := by
  intro M M' l hbase hlEquiv B C p q H' D hlift
  have dm := stableMapDMRealization_dm Y' n β'
  have geom := stableMapRelativePOT_targetIso_square_geom Y' n β' (l.vcomp p) q H'
  exact stableMapRelativePOT_targetIso_of_square Y.structureMap Y'.structureMap e he
    ((n : ℤ) - 3) M M' l hbase hlEquiv B C p q
    (isTargetLift := fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (isTargetLift' := fun h F => IsUniversalStableMapTargetAbsoluteLift Y' n β' (l.vcomp p) q h F)
    D hlift dm.1 dm.2.1 dm.2.2 geom.1 geom.2.1
    (fun hU' F' hF' eF' => targetIso_descent_and_amplitude Y' n β' (l.vcomp p) q dm.1 hU'
      D.hB D.hC geom.2.1 geom.2.2.1 geom.2.2.2 D.h F' hF' eF' D.system D.valid.2.2.2.1)

/-- For an isomorphism `e : Y ≅ Y'` over `Spec ℂ`, there exist a universal square `(B, C, p, q)`
for `M_{0,n}(Y, β)` whose pullback along `g = stableMapPostcompMorphismInv` is a universal square
for `M_{0,n}(Y', e_* β)`, together with compatible `StableMapRelativePOTData` on both squares over
the same base structure map `b`. -/
theorem stableMapRelativePOT_targetIso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let β' : IntegralSingularHomology 2 (ComplexPoint Y'.over) :=
      IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y' n β'
    let g := stableMapPostcompMorphismInv Y Y' e he n β
    g.left.IsFiberwiseEquiv →
    ∃ (B C : StackInGroupoids.{0})
      (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B),
      (∀ Q : ∀ {D E : StackInGroupoids.{0}}, StackInGroupoids.Hom M.X D →
          StackInGroupoids.Hom E D → Prop, Q p q → stableMapUniversalSquareWith Y n β (some Q)) ∧
      (∀ Q : ∀ {D E : StackInGroupoids.{0}}, StackInGroupoids.Hom M'.X D →
          StackInGroupoids.Hom E D → Prop,
        Q (g.left.vcomp p) q → stableMapUniversalSquareWith Y' n β' (some Q)) ∧
      ∃ (D : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap ((n : ℤ) - 3) M p q
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q)
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q)
          (twoFibreProductComm p q) (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F))
        (D' : StableMapRelativePOTData (U := twoFibreProductStack (g.left.vcomp p) q)
          Y'.structureMap ((n : ℤ) - 3) M' (g.left.vcomp p) q
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (g.left.vcomp p) q)
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (g.left.vcomp p) q)
          (twoFibreProductComm (g.left.vcomp p) q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y' n β' (g.left.vcomp p) q h F)),
        D'.b = D.b ∧
        D.pot.IsBaseChangeCompatible D'.pot g.left (𝟙 B.toSchPseudofunctor)
          (Bicategory.rightUnitor (g.left ≫ p : M'.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)).symm := by
  intro β' M M' g hg
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y' n β'
  have hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) :
          Y'.over ⟶ Y.over)) β' :=
    integralHomologyMap_inv_comp_targetIso Y Y' e he β
  let l : StackInGroupoids.Hom M'.X M.X := sliceExtensionMap
    (markedMapPostcompDegreeSlice Y' Y e.symm
      (schemeIso_inv_comp_structureMap e he) n β' β hβback)
  have hl : g.left = l := stableMapPostcompMorphismInv_left Y Y' e he n β
  have hbase : l.vcomp M.toBase = M'.toBase := hl ▸ (Over.w g : g.left.vcomp M.toBase = M'.toBase)
  have hlEquiv : l.IsFiberwiseEquiv := hl ▸ hg
  rw [hl]
  obtain ⟨B, C, p, q, ⟨D⟩, H, H'⟩ :=
    stableMapUniversalSquareWith_targetIso Y Y' e he n β β' hβback
      (fun {_ _} p q => Nonempty (StableMapRelativePOTData (U := twoFibreProductStack p q)
        Y.structureMap ((n : ℤ) - 3) M p q
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q)
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q)
        (twoFibreProductComm p q) (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)))
      (stableMapRelativePOT Y n β)
  have hlift :=
    universalLift_targetIso Y Y' e he n β β' rfl hβback p q D.h D.F D.valid.1
  exact ⟨B, C, p, q, H, H', D,
    stableMapRelativePOT_targetIso_on_lift Y Y' e he n β β' l hbase hlEquiv B C p q H' D hlift⟩

end HodgeAtoms.Stack
