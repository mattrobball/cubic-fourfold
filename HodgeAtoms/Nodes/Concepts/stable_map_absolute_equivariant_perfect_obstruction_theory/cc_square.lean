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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_square_comp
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

/-- The localization comparison intertwines derived and ordinary pullback squares. -/
theorem dmCochainSquareCompatibility
    {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {p a : StackInGroupoids.Hom Y X} {f g : StackInGroupoids.Hom Z Y}
    (comm : f.vcomp p = g.vcomp a)
    (C : CochainComplex (DifferentialStackModules X) ℤ) :
    let L := (dmStackDerivedPullback f hY hZ).map ((dmCochainPullbackComparison p hX hY).app C) ≫
      (dmCochainPullbackComparison f hY hZ).app
        (((dmModulePullback p hX hY).mapHomologicalComplex ccShape).obj C)
    let R := (dmStackDerivedPullback g hY hZ).map ((dmCochainPullbackComparison a hX hY).app C) ≫
      (dmCochainPullbackComparison g hY hZ).app
        (((dmModulePullback a hX hY).mapHomologicalComplex ccShape).obj C)
    (dmDerivedPullbackSquareIso hX hY hY hZ comm (DerivedCategory.Q.obj C)).hom ≫ R =
      L ≫ DerivedCategory.Q.map ((Stacks.CategoryTheory.TwoSquare.mapHomologicalComplex (TwoSquare.mk _ _ _ _ (dmModulePullbackSquare hZ hY hY hX f p g a comm).hom) ccShape).app C) := by
  dsimp only
  have hEq : ∀ {s t : StackInGroupoids.Hom Z X} (e : s = t),
      (dmStackDerivedPullbackEqualityAppIso s t e hX hZ (DerivedCategory.Q.obj C)).hom ≫
        (dmCochainPullbackComparison t hX hZ).app C =
      (dmCochainPullbackComparison s hX hZ).app C ≫ DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex (dmModulePullbackCongr hX hZ e) ccShape).hom.app C) := by
    as_aux_lemma =>
      intro s t e
      subst t
      rw [dmStackDerivedPullbackEqualityAppIso_rfl, dmModulePullbackCongr_def, Iso.refl_hom, Category.id_comp]
      have hh : (NatIso.mapHomologicalComplex (dmModulePullbackCongr hX hZ (rfl : s = s))
          ccShape).hom.app C = 𝟙 _ := by
        rw [dmModulePullbackCongr_def]
        apply HomologicalComplex.hom_ext; intro n
        rfl
      rw [dmModulePullbackCongr_def] at hh
      rw [hh, CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
  refine cochainSquarePaste DerivedCategory.Q ((Functor.mapHomologicalComplexCompIso (dmModulePullbackComp f p hZ hY hX) ccShape).inv.app C)
    ((Functor.mapHomologicalComplexCompIso (dmModulePullbackComp g a hZ hY hX) ccShape).inv.app C)
    ((NatIso.mapHomologicalComplex (dmModulePullbackCongr hX hZ comm) ccShape).hom.app C)
    ((Stacks.CategoryTheory.TwoSquare.mapHomologicalComplex (TwoSquare.mk _ _ _ _ (dmModulePullbackSquare hZ hY hY hX f p g a comm).hom) ccShape).app C) ((dmDerivedPullbackCompIso p f hX hY hZ).app (DerivedCategory.Q.obj C))
    ((dmDerivedPullbackCompIso a g hX hY hZ).app (DerivedCategory.Q.obj C))
    (dmStackDerivedPullbackEqualityAppIso _ _ comm hX hZ (DerivedCategory.Q.obj C)).hom
    (dmDerivedPullbackSquareIso hX hY hY hZ comm (DerivedCategory.Q.obj C)).hom _ _ ((dmCochainPullbackComparison (f.vcomp p) hX hZ).app C)
    ((dmCochainPullbackComparison (g.vcomp a) hX hZ).app C)
    ?_ ?_ (dmCochainComparisonComp hX hY hZ p f C) (dmCochainComparisonComp hX hY hZ a g C)
    (hEq comm)
  · exact dmCochainSquareComp hX hY hZ comm C
  · as_aux_lemma => exact dmDerivedPullbackSquareIso_hom hX hY hY hZ comm (DerivedCategory.Q.obj C)

end HodgeAtoms
