module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
set_option cleanup.letToHave false
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

attribute [local instance] dmModulePullback_additive
local notation "ccShape" => ComplexShape.up ℤ
variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)


unseal dmModulePullback in
/-- The inverse linearization on a complex compares to derived descent under localization. -/
theorem dmCochainLinearizationInverse
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (C.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (C.d n (n + 1))) :
    let p : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X := groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
    ∃ j : ((dmModulePullback a.smul hX hG).mapHomologicalComplex ccShape).obj C ⟶
        ((dmModulePullback p hX hG).mapHomologicalComplex ccShape).obj C,
      (∀ n : ℤ, (lin n).lin.inv = j.f n) ∧
      (linearizedCochainDescentIso hX a hG hT C lin diff (Iso.refl _)).inv ≫
        (dmCochainPullbackComparison p hX hG).app C =
      (dmCochainPullbackComparison a.smul hX hG).app C ≫ DerivedCategory.Q.map j := by
  dsimp only
  let F' := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG
  let A' := dmModulePullback a.smul hX hG
  let j : (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C ⟶
      (A'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C :=
    { f := fun n => (lin n).lin.hom
      comm' := fun i j hij => by
        change i + 1 = j at hij
        subst j
        exact (diff i).symm }
  have hj : ∀ n, IsIso (j.f n) := fun n => (lin n).lin.isIso_hom
  have hj' := HomologicalComplex.Hom.isIso_of_components j
  refine ⟨inv j, ?_, ?_⟩
  · intro n
    symm
    apply (cancel_epi (lin n).lin.hom).mp
    rw [Iso.hom_inv_id]
    exact congrArg (fun m => HomologicalComplex.Hom.f m n) (IsIso.hom_inv_id j)
  · have hp := (actionPullbackCochainComparison hX a hG).1
    simp only [linearizedCochainDescentIso, dmCochainPullbackComparison, id_eq,
      Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, Iso.refl_symm, Functor.mapIso_inv,
      asIso_hom, asIso_inv, Category.assoc, Functor.map_inv]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id,
      Category.id_comp, IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms
