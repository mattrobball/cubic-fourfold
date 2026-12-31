module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.cocycle_trivial.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_alg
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
variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)


/-- The inverse action cocycle holds as an equality of chain maps. -/
theorem dmCochainTermCocycle
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (C.X n)) :
    let p : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X := groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
    ∀ j : ((dmModulePullback a.smul hX hG).mapHomologicalComplex ccShape).obj C ⟶
        ((dmModulePullback p hX hG).mapHomologicalComplex ccShape).obj C,
      (∀ n : ℤ, (lin n).lin.inv = j.f n) →
      ((dmModulePullback a.mulWhisker hG hT).mapHomologicalComplex ccShape).map j ≫
        (Stacks.CategoryTheory.TwoSquare.mapHomologicalComplex (TwoSquare.mk _ _ _ _ (dmModulePullbackSquare hT hG hG hX a.mulWhisker p a.faceDrop p (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).hom) ccShape).app C =
      (Stacks.CategoryTheory.TwoSquare.mapHomologicalComplex (TwoSquare.mk _ _ _ _ (dmModulePullbackSquare hT hG hG hX a.mulWhisker a.smul (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) a.smul a.mul_smul).hom) ccShape).app C ≫
        ((dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hG hT).mapHomologicalComplex ccShape).map j ≫
        (Stacks.CategoryTheory.TwoSquare.mapHomologicalComplex (TwoSquare.mk _ _ _ _ (dmModulePullbackSquare hT hG hG hX (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) p a.faceDrop a.smul (equivariantLinearization_hbq S G a)).hom) ccShape).app C ≫
        ((dmModulePullback a.faceDrop hG hT).mapHomologicalComplex ccShape).map j := by
  intro p j hj
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, Stacks.CategoryTheory.TwoSquare.mapHomologicalComplex_app_f,
    Functor.mapHomologicalComplex_map_f]
  have h := moduleInverseFaceEquation hX a hG hT (lin n).lin (lin n).cocycle
  erw [← hj n]
  exact h

end HodgeAtoms
