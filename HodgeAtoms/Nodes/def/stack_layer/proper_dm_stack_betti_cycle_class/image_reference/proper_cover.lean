module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_proper_of_stack_proper
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "schemeOverAsStack" Z =>
  StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

variable {G : StackOver S}

/-- Every stack over `S` has a morphism to the stack of `S` over itself given by its
structure morphism. -/
theorem exists_toSchemeStackHom :
    ∃ strG : StackOver.Hom G (schemeOverAsStack (Over.mk (𝟙 S))),
      strG.left = G.toBase := by
  refine ⟨Over.homMk G.toBase ?_, rfl⟩
  have hid : (schemeOverAsStack (Over.mk (𝟙 S))).toOver.hom =
      Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor := by
    show schemeStackMap (𝟙 S) =
      Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    exact schemeStackMap_id_eq
  show G.toBase ≫ (schemeOverAsStack (Over.mk (𝟙 S))).toOver.hom = G.toOver.hom
  rw [hid]
  apply strongTrans_eq_of_pt
  intro Y x
  rfl

/-- A finite scheme cover of a proper DM stack is a proper scheme over `ℂ`. -/
theorem isProperZ (hG : IsSeparatedDMFiniteType G) (Z : Over S)
    (p : StackOver.Hom (schemeOverAsStack Z) G)
    (hZ : IsDeligneMumford (schemeOverAsStack Z).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (schemeOverAsStack Z) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (schemeOverAsStack Z))
    (hp : IsProperMorphismDMStacks hZ hG p)
    (hproper : dmFiniteTypeProperStacks.IsProperStack G) :
    AlgebraicGeometry.IsProper Z.hom := by
  classical
  obtain ⟨strG, hstrG⟩ := exists_toSchemeStackHom (G := G)
  have hS : IsSeparatedDMFiniteType (schemeOverAsStack (Over.mk (𝟙 S))) := by
    haveI : AlgebraicGeometry.IsSeparated (Over.mk (𝟙 S)).hom := by
      change AlgebraicGeometry.IsSeparated (𝟙 S)
      infer_instance
    haveI : AlgebraicGeometry.LocallyOfFiniteType (Over.mk (𝟙 S)).hom := by
      change AlgebraicGeometry.LocallyOfFiniteType (𝟙 S)
      infer_instance
    haveI : AlgebraicGeometry.QuasiCompact (Over.mk (𝟙 S)).hom := by
      change AlgebraicGeometry.QuasiCompact (𝟙 S)
      infer_instance
    exact schemeStackOver_dm_ft (Over.mk (𝟙 S))
  have hpStrG : IsProperMorphismDMStacks hG hS strG :=
    properDMStack_hom_isProper hG hS hproper strG
  have hpcomp := dmStackProperComposition hZ hG hS p strG hp hpStrG
  have hf_eq : ((p ≫ strG) :
        (schemeOverAsStack Z).toOver ⟶
          (schemeOverAsStack (Over.mk (𝟙 S))).toOver).left =
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map Z.hom) := by
    have h1 : p.left.vcomp G.toBase = schemeStackMap Z.hom := Over.w p
    show p.left.vcomp strG.left = _
    exact (congrArg (fun τ => p.left.vcomp τ) hstrG).trans
      (h1.trans (schemeStackMap_def Z.hom))
  letI : Z.left.Over S := ⟨Z.hom⟩
  exact schemeProper_of_stackProper Z.hom hZ hS
    ((p ≫ strG) : (schemeOverAsStack Z).toOver ⟶
      (schemeOverAsStack (Over.mk (𝟙 S))).toOver) hf_eq hpcomp

end HodgeAtoms.Stack
