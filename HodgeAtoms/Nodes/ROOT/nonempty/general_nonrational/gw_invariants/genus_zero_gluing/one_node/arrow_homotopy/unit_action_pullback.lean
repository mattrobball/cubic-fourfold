module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Unit[" X "]" =>
  SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- The zero endomorphism of the structure sheaf acts by zero on the derived category. -/
theorem derivedUnitAction_zero {Z : StackInGroupoids.{0}}
    (M : DerivedCategory (DifferentialStackModules Z)) :
    derivedUnitAction (0 : Unit[Z] ⟶ Unit[Z]) M = 0 := by
  have h : ∀ D : CochainComplex (DifferentialStackModules Z) ℤ,
      derivedUnitAction (0 : Unit[Z] ⟶ Unit[Z]) (DerivedCategory.Q.obj D) = 0 := by
    intro D
    refine (HodgeAtoms.derivedUnitAction_Q_obj (0 : Unit[Z] ⟶ Unit[Z]) D 0 ?_).trans
      (DerivedCategory.Q.map_zero _ _)
    intro n
    have z : (0 : (𝟙_ (DifferentialStackModules Z)) ⟶ 𝟙_ (DifferentialStackModules Z)) ▷ (D.X n) = 0 :=
      MonoidalPreadditive.zero_whiskerRight
    refine Eq.trans ?_ (congrArg (fun t => (λ_ (D.X n)).inv ≫ t ≫ (λ_ (D.X n)).hom) z).symm
    simp
  let e := DerivedCategory.Q.objObjPreimageIso M
  have n := HodgeAtoms.derivedUnitAction_naturality (σ := (0 : Unit[Z] ⟶ Unit[Z])) e.hom
  rw [h, zero_comp] at n
  exact (cancel_epi e.hom).1 (n.symm.trans comp_zero.symm)

/-- If multiplication by `σ` pulls back to zero along `g`, then the derived pullback along `g` sends the
arrow `a + σ (φ - a)` to the pullback of `a`. -/
theorem derivedPullback_map_step_of_zero {W Z : StackInGroupoids.{0}} (g : StackInGroupoids.Hom W Z)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) (σ : Unit[Z] ⟶ Unit[Z])
    (h : ∀ A : DifferentialStackModules Z,
      (dmModulePullback g hZ hW).map ((λ_ A).inv ≫ (σ ▷ A) ≫ (λ_ A).hom) = 0)
    {M N : DerivedCategory (DifferentialStackModules Z)} (a φ : M ⟶ N) :
    (dmStackDerivedPullback g hZ hW).map (a + derivedUnitAction σ M ≫ (φ - a)) =
      (dmStackDerivedPullback g hZ hW).map a := by
  haveI := HodgeAtoms.dmStackDerivedPullback_additive g hZ hW
  have z : (0 : (𝟙_ (DifferentialStackModules W)) ⟶ 𝟙_ (DifferentialStackModules W)) ▷
      ((dmModulePullback g hZ hW).obj (𝟙_ (DifferentialStackModules Z))) = 0 :=
    MonoidalPreadditive.zero_whiskerRight
  have k := HodgeAtoms.dmStackDerivedPullback_map_derivedUnitAction g hZ hW (σ := σ)
    (τ := (0 : Unit[W] ⟶ Unit[W])) ((h _).trans (by
      refine Eq.trans ?_ (congrArg (fun t => (λ_ _).inv ≫ t ≫ (λ_ _).hom) z).symm
      simp)) M
  rw [derivedUnitAction_zero] at k
  rw [Functor.map_add, Functor.map_comp, k, zero_comp, add_zero]

/-- If multiplication by `σ` pulls back to the identity along `g`, then the derived pullback along `g`
sends the arrow `a + σ (φ - a)` to the pullback of `φ`. -/
theorem derivedPullback_map_step_of_one {W Z : StackInGroupoids.{0}} (g : StackInGroupoids.Hom W Z)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) (σ : Unit[Z] ⟶ Unit[Z])
    (h : ∀ A : DifferentialStackModules Z,
      (dmModulePullback g hZ hW).map ((λ_ A).inv ≫ (σ ▷ A) ≫ (λ_ A).hom) = 𝟙 _)
    {M N : DerivedCategory (DifferentialStackModules Z)} (a φ : M ⟶ N) :
    (dmStackDerivedPullback g hZ hW).map (a + derivedUnitAction σ M ≫ (φ - a)) =
      (dmStackDerivedPullback g hZ hW).map φ := by
  haveI := HodgeAtoms.dmStackDerivedPullback_additive g hZ hW
  have z : (𝟙 (𝟙_ (DifferentialStackModules W))) ▷
      ((dmModulePullback g hZ hW).obj (𝟙_ (DifferentialStackModules Z))) = 𝟙 _ := id_whiskerRight _ _
  have k := HodgeAtoms.dmStackDerivedPullback_map_derivedUnitAction g hZ hW (σ := σ)
    (τ := 𝟙 Unit[W]) ((h _).trans (by
      refine Eq.trans ?_ (congrArg (fun t => (λ_ _).inv ≫ t ≫ (λ_ _).hom) z).symm
      simp)) M
  rw [HodgeAtoms.derivedUnitAction_id] at k
  rw [Functor.map_add, Functor.map_comp, k, Category.id_comp, Functor.map_sub, add_sub_cancel]

end HodgeAtoms.Stack
