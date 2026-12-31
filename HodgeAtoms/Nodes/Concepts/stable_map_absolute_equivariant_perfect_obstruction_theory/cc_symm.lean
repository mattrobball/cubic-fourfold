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


/-- Reversing the commuting square inverts the derived comparison. -/
theorem dmDerivedSquareSymmetry {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {p a : StackInGroupoids.Hom Y X} {f g : StackInGroupoids.Hom Z Y}
    (comm : f.vcomp p = g.vcomp a) (K : DerivedCategory (DifferentialStackModules X)) :
    (dmDerivedPullbackSquareIso hX hY hY hZ comm K).inv =
      (dmDerivedPullbackSquareIso hX hY hY hZ comm.symm K).hom := by
  have he : ∀ {v w : StackInGroupoids.Hom Z X} (e : v = w),
      (dmStackDerivedPullbackEqualityAppIso _ _ e hX hZ K).hom ≫
        (dmStackDerivedPullbackEqualityAppIso _ _ e.symm hX hZ K).hom = 𝟙 _ := by
    intro v w e
    subst w
    rw [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_hom, Category.id_comp]
  have aux {D : Type (u+2)} [Category.{u+1} D] {A B C E : D}
      (i : A ≅ B) (j : C ≅ E) (x : B ≅ E) (y : E ≅ B)
      (g : A ⟶ C) (k : C ⟶ A)
      (hx : i.hom ≫ x.hom = g ≫ j.hom) (hy : j.hom ≫ y.hom = k ≫ i.hom)
      (hk : g ≫ k = 𝟙 _) : x.inv = y.hom := by
    apply (cancel_epi x.hom).mp
    rw [Iso.hom_inv_id]
    apply (cancel_epi i.hom).mp
    rw [Category.comp_id, ← Category.assoc, hx, Category.assoc, hy, ← Category.assoc, hk,
      Category.id_comp]
  exact aux ((dmDerivedPullbackCompIso p f hX hY hZ).app K)
    ((dmDerivedPullbackCompIso a g hX hY hZ).app K)
    (dmDerivedPullbackSquareIso hX hY hY hZ comm K)
    (dmDerivedPullbackSquareIso hX hY hY hZ comm.symm K)
    _ _ (dmDerivedPullbackSquareIso_hom hX hY hY hZ comm K)
    (dmDerivedPullbackSquareIso_hom hX hY hY hZ comm.symm K) (he comm)

end HodgeAtoms
