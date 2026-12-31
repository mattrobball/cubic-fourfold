module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.complex_dual_sum
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.trace_pair_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import Mathlib.CategoryTheory.Adjunction.Additive

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)

/-- The dual of a zero complex on a Deligne–Mumford stack is zero. -/
theorem bigJFixed_complexDual_isZero {M : StackInGroupoids.{0}} {X : D[M]} (hX : IsZero X) :
    IsZero (complexDual X) := by
  let Z : Fin 0 → D[M] := fun _ => X
  obtain ⟨e, -, -⟩ := bigJFixed_complexDual_sum Z
  have h0 : IsZero (⨁ fun j => complexDual (Z j)) :=
    (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun j => j.elim0)
  have hz : IsZero (⨁ Z) :=
    (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun j => j.elim0)
  have hd : IsZero (complexDual (⨁ Z)) := h0.of_iso e.symm
  let j : X ≅ ⨁ Z := hX.iso hz
  exact hd.of_iso ⟨complexDualMap j.inv, complexDualMap j.hom,
    by rw [← complexDualMap_comp, j.hom_inv_id, complexDualMap_id],
    by rw [← complexDualMap_comp, j.inv_hom_id, complexDualMap_id]⟩

/-- The derived pullback of a zero complex along a map of Deligne–Mumford stacks is zero. -/
theorem bigJFixed_pull_isZero {X Y : StackInGroupoids.{0}} (q : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) {A : D[X]} (hA : IsZero A) :
    IsZero ((dmStackDerivedPullback q hX hY).obj A) := by
  have hL : (dmStackDerivedPullback q hX hY).Additive := dmStackDerivedPullback_additive q hX hY
  exact CategoryTheory.Functor.map_isZero _ hA

/-- The derived direct image of a zero complex along a map of Deligne–Mumford stacks is
zero. -/
theorem bigJFixed_direct_image_isZero {U M : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M) (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    {A : D[U]} (hA : IsZero A) : IsZero ((R*(π,hM,hU)).obj A) := by
  have adj : dmStackDerivedPullback π hM hU ⊣ R*(π,hM,hU) :=
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hM hU)).derivedAdj
  have hL : (dmStackDerivedPullback π hM hU).Additive := dmStackDerivedPullback_additive π hM hU
  have hR : (R*(π,hM,hU)).Additive := adj.right_adjoint_additive
  exact CategoryTheory.Functor.map_isZero _ hA

end HodgeAtoms.Stack
