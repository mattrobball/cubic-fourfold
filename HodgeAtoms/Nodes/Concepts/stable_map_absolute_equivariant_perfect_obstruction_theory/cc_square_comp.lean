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
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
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


/-- On complexes the square map cancels the inverse first composition comparison. -/
theorem dmCochainSquareComp
    {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {p a : StackInGroupoids.Hom Y X} {f g : StackInGroupoids.Hom Z Y}
    (comm : f.vcomp p = g.vcomp a)
    (C : CochainComplex (DifferentialStackModules X) ℤ) :
    (Functor.mapHomologicalComplexCompIso (dmModulePullbackComp f p hZ hY hX) ccShape).inv.app C ≫
      (Stacks.CategoryTheory.TwoSquare.mapHomologicalComplex (TwoSquare.mk _ _ _ _
        (dmModulePullbackSquare hZ hY hY hX f p g a comm).hom) ccShape).app C =
    (NatIso.mapHomologicalComplex (dmModulePullbackCongr hX hZ comm) ccShape).hom.app C ≫
      (Functor.mapHomologicalComplexCompIso (dmModulePullbackComp g a hZ hY hX) ccShape).inv.app C := by
  exact cochainFaceSquareComp (dmModulePullbackComp f p hZ hY hX)
    (dmModulePullbackCongr hX hZ comm) (dmModulePullbackComp g a hZ hY hX)
    _ (dmModulePullbackSquare_def hZ hY hY hX f p g a comm) C

end HodgeAtoms
