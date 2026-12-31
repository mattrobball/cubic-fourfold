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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_mono
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_paste
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_symm
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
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


/-- Transport a chain cocycle through the comparison for localization. -/
theorem dmCochainCocycleOfSquares {X U T : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hG : IsDeligneMumford U) (hT : IsDeligneMumford T)
    (p a : StackInGroupoids.Hom U X) (q r b : StackInGroupoids.Hom T U)
    (hr : r.vcomp p = q.vcomp p) (hs : b.vcomp p = q.vcomp a) (ht : r.vcomp a = b.vcomp a)
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (θ : (dmStackDerivedPullback p hX hG).obj (DerivedCategory.Q.obj C) ≅
      (dmStackDerivedPullback a hX hG).obj (DerivedCategory.Q.obj C))
    (j : ((dmModulePullback a hX hG).mapHomologicalComplex ccShape).obj C ⟶
        ((dmModulePullback p hX hG).mapHomologicalComplex ccShape).obj C)
    (hj : θ.inv ≫ (dmCochainPullbackComparison p hX hG).app C =
      (dmCochainPullbackComparison a hX hG).app C ≫ DerivedCategory.Q.map j)
    (hflat : IsRepresentableWith (HoldsViaSome @Flat) (q.vcomp p))
    (hc :
      ((dmModulePullback r hG hT).mapHomologicalComplex ccShape).map j ≫
        (Stacks.CategoryTheory.TwoSquare.mapHomologicalComplex (TwoSquare.mk _ _ _ _ (dmModulePullbackSquare hT hG hG hX r p q p hr).hom) ccShape).app C =
      (Stacks.CategoryTheory.TwoSquare.mapHomologicalComplex (TwoSquare.mk _ _ _ _ (dmModulePullbackSquare hT hG hG hX r a b a ht).hom) ccShape).app C ≫
        ((dmModulePullback b hG hT).mapHomologicalComplex ccShape).map j ≫
        (Stacks.CategoryTheory.TwoSquare.mapHomologicalComplex (TwoSquare.mk _ _ _ _ (dmModulePullbackSquare hT hG hG hX b p q a hs).hom) ccShape).app C ≫
        ((dmModulePullback q hG hT).mapHomologicalComplex ccShape).map j) :
    (dmStackDerivedPullback r hG hT).mapIso θ =
      dmDerivedCocycleIso hX hG hT inferInstance inferInstance inferInstance
        hr hs.symm ht.symm (DerivedCategory.Q.obj C) θ := by
  rw [dmDerivedCocycleIso_eq]
  refine cochainCocyclePaste DerivedCategory.Q DerivedCategory.Q
    (dmCochainPullbackComparison r hG hT) (dmCochainPullbackComparison q hG hT)
    (dmCochainPullbackComparison b hG hT)
    ((dmCochainPullbackComparison p hX hG).app C)
    ((dmCochainPullbackComparison a hX hG).app C) j θ hj _ _ _
    (dmDerivedPullbackSquareIso hX hG hG hT hr (DerivedCategory.Q.obj C))
    (dmDerivedPullbackSquareIso hX hG hG hT hs.symm (DerivedCategory.Q.obj C))
    (dmDerivedPullbackSquareIso hX hG hG hT ht.symm (DerivedCategory.Q.obj C))
    (dmCochainSquareCompatibility hX hG hT hr C) ?_ ?_ hc
    (dmCochainCompositeMono hX hG hT p q C hflat)
  · rw [dmDerivedSquareSymmetry]
    exact dmCochainSquareCompatibility hX hG hT hs C
  · rw [dmDerivedSquareSymmetry]
    exact dmCochainSquareCompatibility hX hG hT ht C

end HodgeAtoms
