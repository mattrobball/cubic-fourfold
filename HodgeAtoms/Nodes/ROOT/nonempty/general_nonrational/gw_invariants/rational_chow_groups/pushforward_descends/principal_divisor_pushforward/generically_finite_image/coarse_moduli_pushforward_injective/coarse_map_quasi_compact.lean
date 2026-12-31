module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.atlas_base_change_surjective_on_stack_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.separated_stack_scheme_pair_qc
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `coarse_map_proper`: a coarse map is intrinsically relatively quasi-compact
(condition (1) of `IsProperMorphismDMStacks`). -/
@[blueprint "coarse_map_quasi_compact"]
theorem coarseMap_quasiCompact {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (π : StackOver.Hom Z (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Z hZ.1 hZ.2.1 hZ.2.2 M.left π.left) :
    ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofAlgSpace M).X)
      (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _)
        ((Classical.choose (points_map_continuous
          (X := twoFibreProductStack π.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left t))) ⁻¹' V) := by
  intro T t V hVopen hV
  obtain ⟨A, hAqc, _⟩ := hZ.2.2.2
  let a : StackInGroupoids.Hom (schemeStack A.U) Z.X := A.map
  let aT := Classical.choose (points_map_continuous
    (X := twoFibreProductStack (a.vcomp π.left) t) (Y := schemeStack T)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp π.left) t))
  let pT := Classical.choose (points_map_continuous
    (X := twoFibreProductStack π.left t) (Y := schemeStack T)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left t))
  obtain ⟨q, hq, hSurj, hComm⟩ :=
    atlas_base_change_surjective_on_stack_points π.left A t
  have hK : @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (aT ⁻¹' V) := by
    refine separated_stack_scheme_pair_qc hM.2.1 (a.vcomp π.left) t ?_ V hVopen hV
    let idU : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op A.U)) := ⟨⟨𝟙 A.U⟩⟩
    let x := (a.app (.mk (op A.U))).toFunctor.obj idU
    change QuasiCompact ((StackOver.ofAlgSpace M).str
      ((π.left.app (.mk (op A.U))).toFunctor.obj x))
    exact (π.str_app A.U x).symm ▸ hAqc
  have hPreimage : aT ⁻¹' V = q ⁻¹' (pT ⁻¹' V) := by
    ext z
    change (aT z ∈ V) ↔ pT (q z) ∈ V
    rw [show pT (q z) = aT z from hComm z]
  have hImage : q '' (aT ⁻¹' V) = pT ⁻¹' V :=
    (congrArg (Set.image q) hPreimage).trans (Set.image_preimage_eq _ hSurj)
  change @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (pT ⁻¹' V)
  exact hImage ▸ @IsCompact.image _ _ (dmFiniteTypeProperStacks.pointsTopology _)
    (dmFiniteTypeProperStacks.pointsTopology _) _ _ hK hq

end HodgeAtoms.Stack
