module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_comp.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_alg
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_paste_square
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


/-- A flat composite suffices for the iterated localization comparison to be monic. -/
theorem dmCochainCompositeMono {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (p : StackInGroupoids.Hom Y X) (f : StackInGroupoids.Hom Z Y)
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (h : IsRepresentableWith (HoldsViaSome @Flat) (f.vcomp p)) :
    Mono ((dmStackDerivedPullback f hY hZ).map ((dmCochainPullbackComparison p hX hY).app C) ≫
      (dmCochainPullbackComparison f hY hZ).app
        (((dmModulePullback p hX hY).mapHomologicalComplex ccShape).obj C)) := by
  have hi := dmCochainComparisonFlat _ hX hZ h
  have hp := dmCochainComparisonComp hX hY hZ p f C
  have e := (Iso.eq_inv_comp ((dmDerivedPullbackCompIso p f hX hY hZ).app (DerivedCategory.Q.obj C))).mpr hp
  rw [e]
  infer_instance

end HodgeAtoms
