module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import StacksFrontier.Algebra.Homology.InternalHomComplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose_single_pairing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_bidual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)


/-- Dualizing an evaluated tangent summand recovers the pullback of its cotangent module. -/
theorem bigJFixed_node_bidual {Y U : StackInGroupoids.{0}}
    (ev : StackInGroupoids.Hom U Y) (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U)
    (P : DifferentialStackModules Y)
    (hp : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y]) P) :
    let A := (DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj P
    Nonempty (complexDual ((dmStackDerivedPullback ev hY hU).obj (complexDual A)) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((dmModulePullback ev hY hU).obj P)) := by
  intro A
  let G := dmStackDerivedPullback ev hY hU
  have ha : IsBundleComplex A := ⟨P,hp,⟨Iso.refl _⟩⟩
  have := bigJFixed_dualPullback_isIso hU hY ev ha
  let e := asIso (dualPullback hY hU ev A)
  let d : complexDual (G.obj (complexDual A)) ≅ complexDual (complexDual (G.obj A)) :=
    { hom := complexDualMap e.inv
      inv := complexDualMap e.hom
      hom_inv_id := by rw [← complexDualMap_comp,Iso.hom_inv_id,complexDualMap_id]
      inv_hom_id := by rw [← complexDualMap_comp,Iso.inv_hom_id,complexDualMap_id] }
  obtain ⟨f⟩ := bigJFixed_pullSingle hY hU ev P hp
  have hg : IsBundleComplex (G.obj A) :=
    ⟨_,dmModulePullback_isFiniteLocallyFree ev hY hU _ hp,⟨f⟩⟩
  let := derivedSheafMonoidalClosedData Ret[U]
  have := bigJFixed_bundle_bidual hg
  exact ⟨d ≪≫ (asIso (TauCeti.doubleDualMap (G.obj A))).symm ≪≫ f⟩
end HodgeAtoms.Stack
