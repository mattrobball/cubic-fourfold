module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.graph_comparison_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.base_change_points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `properDMStack_hom_isProper`: the maps on points of 2-fibre products of a morphism
from a proper DM stack to a separated finite-type DM stack are closed. Here `h_T` is
`schemeStack T`, the stack of the scheme `T` (`def.stack_layer.scheme_stack`). -/
@[blueprint "proper_dm_stack_hom_is_proper_closed"]
theorem properDMStack_hom_isProper_closed {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hXproper : dmFiniteTypeProperStacks.IsProperStack X)
    (p : StackOver.Hom X Y) :
    let pT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
        dmFiniteTypeProperStacks.points (twoFibreProductStack p.left t) →
          dmFiniteTypeProperStacks.points (schemeStack T) := fun T t =>
      Classical.choose (points_map_continuous (X := twoFibreProductStack p.left t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
        @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
          (dmFiniteTypeProperStacks.pointsTopology _) (pT T t)) := by
  intro pT T t
  let s : StackInGroupoids.Hom (schemeStack T) (schemeStack B) :=
    Pseudofunctor.StrongTrans.vcomp t Y.toBase
  obtain ⟨L, -, ⟨eL⟩, hL⟩ := properDMStack_hom_graphComparison_closed hX hY p T t
  have hLmap : Classical.choose (points_map_continuous L) = stackPointsMap L := by
    funext x
    induction x using Quot.ind with
    | _ a =>
      rcases a with ⟨S, hS, a⟩
      rw [stackPointsMap_mk]
      exact pointsMap_mk L S hS a
  rw [← hLmap] at hL
  have hq := universallyClosedStack_twoFibreProductSnd_isClosedMap hXproper.2.2 T s
  have hcomp : Classical.choose (points_map_continuous (X := twoFibreProductStack X.toBase s)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase s)) ∘
      Classical.choose (points_map_continuous L) = pT T t := by
    funext x
    induction x using Quot.ind with
    | _ a =>
    rcases a with ⟨S, hS, a⟩
    have h1 := pointsMap_mk L S hS a
    have h2 := pointsMap_mk (A := twoFibreProductStack X.toBase s) (C := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase s) S hS ((L.app (.mk (op S))).toFunctor.obj a)
    have h3 := pointsMap_mk (A := twoFibreProductStack p.left t) (C := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t) S hS a
    refine ((congrArg _ h1).trans h2).trans (Eq.trans ?_ h3.symm)
    refine Quot.sound ⟨S, hS, 𝟙 S, 𝟙 S, ⟨?_⟩⟩
    exact ((schemeStack T).toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eL (.mk (op S)))).app a)
  let _ : ∀ A : StackInGroupoids.{u}, TopologicalSpace (dmFiniteTypeProperStacks.points A) :=
    dmFiniteTypeProperStacks.pointsTopology
  rw [← hcomp]
  exact hq.comp hL

end HodgeAtoms.Stack
