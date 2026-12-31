module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Spectral.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.atlas_base_change_surjective_on_stack_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.separated_stack_scheme_pair_qc

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "coarse_square_proper.base_conditions.quasi_compact"]
theorem coarseSquare_proper_baseConditions_quasiCompact {K : Type u} [Field K]
    (M' M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM' : IsDeligneMumford (StackOver.ofAlgSpace M').X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M') ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M'))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (g : StackOver.Hom (StackOver.ofAlgSpace M') (StackOver.ofAlgSpace M)) :
    let pT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom
        (schemeStack T) (StackOver.ofAlgSpace M).X),
        dmFiniteTypeProperStacks.points
            (twoFibreProductStack g.left t) →
          dmFiniteTypeProperStacks.points (schemeStack T) := fun T t =>
      Classical.choose (points_map_continuous (X := twoFibreProductStack g.left t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom
        (schemeStack T) (StackOver.ofAlgSpace M).X),
      @_root_.IsSpectralMap _ _ (dmFiniteTypeProperStacks.pointsTopology
          (twoFibreProductStack g.left t))
        (dmFiniteTypeProperStacks.pointsTopology (schemeStack T)) (pT T t)) := by
  intro pT T t
  letI : ∀ A : StackInGroupoids.{u}, TopologicalSpace (dmFiniteTypeProperStacks.points A) :=
    dmFiniteTypeProperStacks.pointsTopology
  refine ⟨(Classical.choose_spec (points_map_continuous
      (X := twoFibreProductStack g.left t) (Y := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))).1, ?_⟩
  intro V hVopen hV
  obtain ⟨A, hAqc, _⟩ := hM'.2.2.2
  let a : StackInGroupoids.Hom (schemeStack A.U) (StackOver.ofAlgSpace M').X := A.map
  let aT := Classical.choose (points_map_continuous
    (X := twoFibreProductStack (a.vcomp g.left) t) (Y := schemeStack T)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp g.left) t))
  obtain ⟨q, hq, hSurj, hComm⟩ :=
    atlas_base_change_surjective_on_stack_points g.left A t
  have hK : @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (aT ⁻¹' V) := by
    refine separated_stack_scheme_pair_qc hM.2.1 (a.vcomp g.left) t ?_ V hVopen hV
    let idU : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op A.U)) := ⟨⟨𝟙 A.U⟩⟩
    let x := (a.app (.mk (op A.U))).toFunctor.obj idU
    change QuasiCompact ((StackOver.ofAlgSpace M).str
      ((g.left.app (.mk (op A.U))).toFunctor.obj x))
    exact (g.str_app A.U x).symm ▸ hAqc
  have hPreimage : aT ⁻¹' V = q ⁻¹' (pT T t ⁻¹' V) := by
    ext z
    change (aT z ∈ V) ↔ pT T t (q z) ∈ V
    rw [show pT T t (q z) = aT z from hComm z]
  have hImage : q '' (aT ⁻¹' V) = pT T t ⁻¹' V :=
    (congrArg (Set.image q) hPreimage).trans (Set.image_preimage_eq _ hSurj)
  exact hImage ▸ @IsCompact.image _ _ (dmFiniteTypeProperStacks.pointsTopology _)
    (dmFiniteTypeProperStacks.pointsTopology _) _ _ hK hq

end HodgeAtoms.Stack

