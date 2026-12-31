module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.atlas_base_change_surjective_on_stack_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.separated_stack_scheme_pair_qc
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism over `B` between separated finite-type DM stacks is intrinsically relatively
quasi-compact. -/
theorem separatedDMStack_hom_isQuasiCompact {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) :
    let pT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
        dmFiniteTypeProperStacks.points (twoFibreProductStack p.left t) →
          dmFiniteTypeProperStacks.points (schemeStack T) := fun T t =>
      Classical.choose (points_map_continuous (X := twoFibreProductStack p.left t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
        (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (pT T t ⁻¹' V)) := by
  dsimp only
  intro T t V hVopen hV
  obtain ⟨A, hAqc, _⟩ := hX.2.2.2
  let a : StackInGroupoids.Hom (schemeStack A.U) X.X := A.map
  let aT := Classical.choose (points_map_continuous
    (X := twoFibreProductStack (a.vcomp p.left) t) (Y := schemeStack T)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp p.left) t))
  let pT := Classical.choose (points_map_continuous
    (X := twoFibreProductStack p.left t) (Y := schemeStack T)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))
  obtain ⟨q, hq, hSurj, hComm⟩ := atlas_base_change_surjective_on_stack_points p.left A t
  have hK : @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (aT ⁻¹' V) := by
    refine separated_stack_scheme_pair_qc hY.2.1 (a.vcomp p.left) t ?_ V hVopen hV
    let idU : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op A.U)) := ⟨⟨𝟙 A.U⟩⟩
    let x := (a.app (.mk (op A.U))).toFunctor.obj idU
    change QuasiCompact (Y.str ((p.left.app (.mk (op A.U))).toFunctor.obj x))
    exact (p.str_app A.U x).symm ▸ hAqc
  have hPreimage : aT ⁻¹' V = q ⁻¹' (pT ⁻¹' V) := by
    ext z
    change (aT z ∈ V) ↔ pT (q z) ∈ V
    rw [show pT (q z) = aT z from hComm z]
  have hImage : q '' (aT ⁻¹' V) = pT ⁻¹' V :=
    (congrArg (Set.image q) hPreimage).trans (Set.image_preimage_eq _ hSurj)
  change @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (pT ⁻¹' V)
  exact hImage ▸ @IsCompact.image _ _ (dmFiniteTypeProperStacks.pointsTopology _)
    (dmFiniteTypeProperStacks.pointsTopology _) _ _ hK hq

/-- Step of `properDMStack_hom_isProper`: intrinsic relative quasi-compactness of a morphism
from a proper DM stack to a separated finite-type DM stack. -/
@[blueprint "proper_dm_stack_hom_is_proper_qc"]
theorem properDMStack_hom_isProper_qc {B : Scheme.{u}} {X Y : StackOver B}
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
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
        (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (pT T t ⁻¹' V)) :=
  separatedDMStack_hom_isQuasiCompact hX hY p

end HodgeAtoms.Stack
