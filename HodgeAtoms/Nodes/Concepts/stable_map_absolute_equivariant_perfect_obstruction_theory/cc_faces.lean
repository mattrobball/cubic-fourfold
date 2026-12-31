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
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_alg
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_square_app
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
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

/-- Reassemble three module squares from an equation between the composite pullbacks. -/
theorem moduleFaceOfExpanded {X U T : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hG : IsDeligneMumford U) (hT : IsDeligneMumford T)
    (p a : StackInGroupoids.Hom U X) (q r b : StackInGroupoids.Hom T U)
    (hr : r.vcomp p = q.vcomp p) (hs : b.vcomp p = q.vcomp a) (ht : r.vcomp a = b.vcomp a)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (lin : (dmModulePullback p hX hG).obj M ≅ (dmModulePullback a hX hG).obj M)
    (h : HEq (dmModulePullbackHom r hT hG hX lin.inv)
      (dmModulePullbackHom b hT hG hX lin.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hT).obj M) hs) ≫
          dmModulePullbackHom q hT hG hX lin.inv)) :
    (dmModulePullback r hG hT).map lin.inv ≫ (dmModulePullbackSquare hT hG hG hX r p q p hr).hom.app M =
    (dmModulePullbackSquare hT hG hG hX r a b a ht).hom.app M ≫ (dmModulePullback b hG hT).map lin.inv ≫
      (dmModulePullbackSquare hT hG hG hX b p q a hs).hom.app M ≫ (dmModulePullback q hG hT).map lin.inv := by
  have z := (CategoryTheory.conj_eqToHom_iff_heq _ _
    (congrArg (fun k => (dmModulePullback k hX hT).obj M) ht)
    (congrArg (fun k => (dmModulePullback k hX hT).obj M) hr)).mpr h
  refine cochainFaceCancellation
    (dmModulePullbackComp r a hT hG hX)
    (dmModulePullbackComp r p hT hG hX)
    (dmModulePullbackComp b a hT hG hX)
    (dmModulePullbackComp b p hT hG hX)
    (dmModulePullbackComp q a hT hG hX)
    (dmModulePullbackComp q p hT hG hX)
    M _ _ _
    ((dmModulePullback r hG hT).map lin.inv)
    ((dmModulePullback b hG hT).map lin.inv)
    ((dmModulePullback q hG hT).map lin.inv)
    _ _ _
    (dmModulePullbackSquare_hom_app hX hG hT ht M)
    (dmModulePullbackSquare_hom_app hX hG hT hs M)
    (dmModulePullbackSquare_hom_app hX hG hT hr M)
    ?_
  rw [dmModulePullbackHom_def, dmModulePullbackHom_def, dmModulePullbackHom_def] at z
  have he := congrArg (fun f => f ≫ eqToHom
    (congrArg (fun k => (dmModulePullback k hX hT).obj M) hr)) z
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using he

end HodgeAtoms
