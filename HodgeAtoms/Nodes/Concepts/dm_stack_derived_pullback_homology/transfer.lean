module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_truncated_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.smooth_surjective_pullback_zero_geometric_stalks
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.reflect
import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.geometric_stalks_detect_zero_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_pullback

/-! # Moving the obstruction theory conditions along a map of Deligne–Mumford stacks

A morphism `φ' : K' ⟶ L'` which is the derived pullback of `φ : K ⟶ L`, up to isomorphisms of its
source and target, inherits from `φ` the condition of being invertible on `H⁰` and surjective on
`H⁻¹`. For a smooth surjective map the converse holds. -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- If `φ'` is the derived pullback of `φ`, up to isomorphism, and `φ` is invertible on `H⁰` and
surjective on `H⁻¹`, then so is `φ'`. -/
theorem lowDegree_of_pullback_iso
    {X F : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {K L : DerivedCategory (DifferentialStackModules X)} (φ : K ⟶ L)
    (hK : K.IsLE 0) (hL : L.IsLE 0)
    {K' L' : DerivedCategory (DifferentialStackModules F)} (φ' : K' ⟶ L')
    (ε : (dmStackDerivedPullback i hX hF).obj K ≅ K')
    (m : (dmStackDerivedPullback i hX hF).obj L ⟶ L') (hm : IsIso m)
    (h : ε.hom ≫ φ' = (dmStackDerivedPullback i hX hF).map φ ≫ m)
    (h0 : IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map φ))
    (hm1 : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) (-1)).map φ)) :
    IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules F) 0).map φ') ∧
      Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules F) (-1)).map φ') := by
  obtain ⟨k0, k1⟩ := dmStackDerivedPullback_homology_iso_epi i hX hF φ hK hL h0 hm1
  have he : φ' = ε.inv ≫ (dmStackDerivedPullback i hX hF).map φ ≫ m :=
    (Iso.eq_inv_comp ε).mpr h
  rw [he, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact ⟨inferInstance, inferInstance⟩

/-- If `φ'` is the derived pullback of `φ` along a smooth surjective map, up to isomorphism, and
`φ'` is invertible on `H⁰` and surjective on `H⁻¹`, then so is `φ`. -/
theorem lowDegree_of_smoothSurjective_pullback_iso
    {X F : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hi : SmoothSurjectiveDMStackHom hF hX i)
    {K L : DerivedCategory (DifferentialStackModules X)} (φ : K ⟶ L)
    (hK : K.IsLE 0) (hL : L.IsLE 0)
    {K' L' : DerivedCategory (DifferentialStackModules F)} (φ' : K' ⟶ L')
    (ε : (dmStackDerivedPullback i hX hF).obj K ≅ K')
    (m : (dmStackDerivedPullback i hX hF).obj L ⟶ L') (hm : IsIso m)
    (h : ε.hom ≫ φ' = (dmStackDerivedPullback i hX hF).map φ ≫ m)
    (h0 : IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules F) 0).map φ'))
    (hm1 : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules F) (-1)).map φ')) :
    IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map φ) ∧
      Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) (-1)).map φ) := by
  have he : (dmStackDerivedPullback i hX hF).map φ = ε.hom ≫ φ' ≫ (asIso m).inv := by
    rw [← Category.assoc, h, Category.assoc]
    exact ((congrArg (_ ≫ ·) (asIso m).hom_inv_id).trans (Category.comp_id _)).symm
  refine smoothSurjective_reflects_lowDegree i hX hF hi φ hK hL ?_ ?_ <;>
  · rw [he, Functor.map_comp, Functor.map_comp]
    infer_instance

/-- A bounded above complex lies in degrees at most zero if its derived pullback along a smooth
surjective map does. -/
theorem isLE_zero_of_smoothSurjective_pullback
    {X F : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hi : SmoothSurjectiveDMStackHom hF hX i)
    (K : DerivedCategory (DifferentialStackModules X)) (n : ℕ) (hK : K.IsLE n)
    (h : ((dmStackDerivedPullback i hX hF).obj K).IsLE 0) : K.IsLE 0 := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    have hK' : K.IsLE ((n : ℤ) + 1) := by exact_mod_cast hK
    have hz : IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules F)
        ((n : ℤ) + 1)).obj ((dmStackDerivedPullback i hX hF).obj K)) :=
      (DerivedCategory.isLE_iff _ 0).mp h _ (by omega)
    have e := Sheaf.ringedToposTotalLeftPullback_homologyIso _ _
      (inducedEtaleRingedToposMorphism i hX hF) ((n : ℤ) + 1) K
    have hz' : IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules X)
        ((n : ℤ) + 1)).obj K) :=
      geometricStalks_detectZeroModule _
        (smoothSurjectivePullbackZero_allModules hX hF i hi _ (IsZero.of_iso hz e.symm))
    refine ih ((DerivedCategory.isLE_iff K (n : ℤ)).mpr fun j hj => ?_)
    by_cases hj' : j = (n : ℤ) + 1
    · subst hj'
      exact hz'
    · exact (DerivedCategory.isLE_iff K _).mp hK' j (by omega)

end HodgeAtoms.Stack
