module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_equiv_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_inverse_partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.slice_formula_for_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.two_fibre_product_piece_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.piece_arrow

public noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory


/-- Restrict compatible global obstruction data to a clopen partition and
its inverse image, and compute the same virtual class by both sums. -/
theorem relabelPartitionAssembly
    (Y : SmoothProjectiveComplexVariety) (d_Y : ℕ)
    [SmoothOfRelativeDimension d_Y Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (g : StackOver.Hom (stableMapDMRealization Y n β) (stableMapDMRealization Y n β))
    (hgFlat : IsFlatMorphismDMStacks g.left)
    (hgPure : IsPureRelativeDimensionDMStacks g.left 0)
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (π : StackInGroupoids.Hom C B)
    (old : @StableMapRelativePOTData Y.scheme (Spec (.of ℂ)) Y.structureMap _ ((n : ℤ) - 3)
      (stableMapDMRealization Y n β) B C (twoFibreProductStack p π) p π
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p π) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p π)
      (twoFibreProductComm.{0, 1} p π)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p π h F))
    (iB : StackOver.Hom (⟨B, old.b⟩ : StackOver (Spec (.of ℂ))) ⟨B, old.b⟩)
    (e : (g.left ≫ p : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅
      p ≫ iB.left)
    (hcart : HodgeAtoms.IsTwoCartesianWithCell p iB.left g.left p e)
    (hCompat : old.pot.IsBaseChangeCompatible old.pot g.left iB.left e)
    (hVfcOld : ∀ z : RationalChowDegreeFamily (stableMapDMRealization Y n β).X,
      IsVirtualFundamentalClassOnSlice (U := twoFibreProductStack p π)
        Y d_Y n β (stableMapDMRealization Y n β) p π
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p π)
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p π)
        (twoFibreProductComm.{0, 1} p π)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p π h F) z →
      virtualFundamentalClass Y n β = z) :
    let M := stableMapDMRealization Y n β
          let hM : IsSeparatedDMFiniteType M := ⟨old.hM, old.hSep, old.hFT⟩
          ∃ (ι : Type) (_hFin : Fintype ι)
            (partition : ConePresentationPartition M ι)
            (hPiece : ∀ idx : ι, IsSeparatedDMFiniteType ((partition.piece idx).toStackOver M))
            (hProper : ∀ idx : ι,
              IsProperMorphismDMStacks (hPiece idx) hM ((partition.piece idx).inclusionOver M))
            (hPiece' : ∀ idx : ι,
              IsSeparatedDMFiniteType
                (StackOver.twoFibreProduct ((partition.piece idx).inclusionOver M) g))
            (hProper' : ∀ idx : ι,
              IsProperMorphismDMStacks (hPiece' idx) hM
                (StackOver.twoFibreProductSnd ((partition.piece idx).inclusionOver M) g))
            (_hFlatPiece : ∀ idx : ι,
              IsFlatMorphismDMStacks
                (StackOver.twoFibreProductFst ((partition.piece idx).inclusionOver M) g).left)
            (_hPurePiece : ∀ idx : ι,
              IsPureRelativeDimensionDMStacks
                (StackOver.twoFibreProductFst ((partition.piece idx).inclusionOver M) g).left 0)
            (r₁ r₀ : ι → ℕ),
            let j_i (idx : ι) : StackOver.Hom ((partition.piece idx).toStackOver M) M :=
              (partition.piece idx).inclusionOver M
            let M'_i (idx : ι) : StackOver (Spec (.of ℂ)) :=
              StackOver.twoFibreProduct (j_i idx) g
            let r_i (idx : ι) : StackOver.Hom (M'_i idx) ((partition.piece idx).toStackOver M) :=
              StackOver.twoFibreProductFst (j_i idx) g
            let j'_i (idx : ι) : StackOver.Hom (M'_i idx) M :=
              StackOver.twoFibreProductSnd (j_i idx) g
            let p_i (idx : ι) : StackOver.Hom ((partition.piece idx).toStackOver M) ⟨B, old.b⟩ :=
              (show StackOver.toOver ((partition.piece idx).toStackOver M) ⟶
                StackOver.toOver M from j_i idx) ≫
              (show StackOver.toOver M ⟶ StackOver.toOver ⟨B, old.b⟩ from old.pOver)
            let p'_i (idx : ι) : StackOver.Hom (M'_i idx) ⟨B, old.b⟩ :=
              (show StackOver.toOver (M'_i idx) ⟶ StackOver.toOver M from j'_i idx) ≫
              (show StackOver.toOver M ⟶ StackOver.toOver ⟨B, old.b⟩ from old.pOver)
            ∃ (pot_i : ∀ idx : ι,
                RelativePerfectObstructionTheory (p_i idx).left (hPiece idx).1 old.hB_dim.1)
              (pot'_i : ∀ idx : ι,
                RelativePerfectObstructionTheory (p'_i idx).left (hPiece' idx).1 old.hB_dim.1)
              (e_i : ∀ idx : ι,
                ((r_i idx).left ≫ (p_i idx).left :
                  (M'_i idx).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅
                  (p'_i idx).left ≫ iB.left)
              (w_i : ∀ idx : ι,
                BehrendFantechiConeWitness (hPiece idx) old.hB_dim (p_i idx) (pot_i idx)
                  (r₁ idx) (r₀ idx))
              (w'_i : ∀ idx : ι,
                BehrendFantechiConeWitness (hPiece' idx) old.hB_dim (p'_i idx) (pot'_i idx)
                  (r₁ idx) (r₀ idx)),
              (∀ idx : ι,
                HodgeAtoms.IsTwoCartesianWithCell (p_i idx).left iB.left
                  (r_i idx).left (p'_i idx).left (e_i idx) ∧
                (pot_i idx).IsBaseChangeCompatible (pot'_i idx) (r_i idx).left iB.left (e_i idx)) ∧
              (∀ k : ℤ,
                virtualFundamentalClass Y n β k =
                  ∑ idx : ι,
                    chowProperPushforward ℂ k (hPiece idx) hM (j_i idx) (hProper idx)
                      (if hk : ((n : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ) = k then
                        rationalChowReindex hk
                          (behrendFantechiVirtualClass (hPiece idx) old.hB_dim (p_i idx)
                            (pot_i idx) (w_i idx))
                      else 0)) ∧
              (∀ k : ℤ,
                virtualFundamentalClass Y n β k =
                  ∑ idx : ι,
                    chowProperPushforward ℂ k (hPiece' idx) hM (j'_i idx) (hProper' idx)
                      (if hk : ((n : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ) = k then
                        rationalChowReindex hk
                          (behrendFantechiVirtualClass (hPiece' idx) old.hB_dim (p'_i idx)
                            (pot'_i idx) (w'_i idx))
                      else 0)) := by
  intro M hM
  obtain ⟨⟨ι, hFin, partition, hPiece, hProper, r₁, r₀, pot_i, hConeOldInit, hSpecOld⟩,
      ⟨z_old, hSliceOld, hRuleOld⟩⟩ :=
    sliceFormulaForData (U := twoFibreProductStack p π) Y d_Y n β M rfl p π
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p π)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p π)
      (twoFibreProductComm.{0, 1} p π)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p π h F)
      ⟨p, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ old
  let _ : Fintype ι := hFin
  have hzOldEq : virtualFundamentalClass Y n β = z_old := hVfcOld z_old hSliceOld
  let j_i (idx : ι) : StackOver.Hom ((partition.piece idx).toStackOver M) M :=
    (partition.piece idx).inclusionOver M
  let M'_i (idx : ι) : StackOver (Spec (.of ℂ)) := StackOver.twoFibreProduct (j_i idx) g
  let g_i (idx : ι) : StackOver.Hom (M'_i idx) ((partition.piece idx).toStackOver M) :=
    StackOver.twoFibreProductFst (j_i idx) g
  let j'_i (idx : ι) : StackOver.Hom (M'_i idx) M :=
    StackOver.twoFibreProductSnd (j_i idx) g
  let hPiece' (idx : ι) : IsSeparatedDMFiniteType (M'_i idx) :=
    twoFibreProduct_dmFiniteType hM hM (hPiece idx) g (j_i idx)
  have hProper' (idx : ι) : IsProperMorphismDMStacks (hPiece' idx) hM (j'_i idx) :=
    twoFibreProductSnd_isProper_of_isTwoCartesian hM hM (hPiece idx) g (j_i idx)
      (hPiece' idx) (hProper idx)
  have hGeom (idx : ι) := twoFibreProductFst_flat_pureDimension_of_isTwoCartesian
    hM hM (hPiece idx) g (j_i idx) hgFlat 0 hgPure
  let pOver : StackOver.Hom M ⟨B, old.b⟩ :=
    Over.homMk p ((congrArg (fun f : StackInGroupoids.Hom M.X B =>
      (f ≫ old.b : M.X.toSchPseudofunctor ⟶ _)) old.hpOver.symm).trans old.pOver.w)
  have hpo : old.pOver = pOver := Over.OverMorphism.ext old.hpOver
  let p_i (idx : ι) : StackOver.Hom ((partition.piece idx).toStackOver M) ⟨B, old.b⟩ :=
    Over.homMk ((j_i idx).left ≫ p :
        ((partition.piece idx).toStackOver M).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      ((congrArg (fun f : StackInGroupoids.Hom M.X B =>
          ((j_i idx).left ≫ f :
            ((partition.piece idx).toStackOver M).X.toSchPseudofunctor ⟶
              B.toSchPseudofunctor) ≫ old.b)
          old.hpOver.symm).trans
        ((Category.assoc (j_i idx).left old.pOver.left old.b).trans
          ((congrArg ((j_i idx).left ≫ ·) old.pOver.w).trans (j_i idx).w)))
  let p'_i (idx : ι) : StackOver.Hom (M'_i idx) ⟨B, old.b⟩ :=
    Over.homMk ((j'_i idx).left ≫ p :
        (M'_i idx).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      ((congrArg (fun f : StackInGroupoids.Hom M.X B =>
          ((j'_i idx).left ≫ f :
            (M'_i idx).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≫ old.b)
          old.hpOver.symm).trans
        ((Category.assoc (j'_i idx).left old.pOver.left old.b).trans
          ((congrArg ((j'_i idx).left ≫ ·) old.pOver.w).trans (j'_i idx).w)))
  -- Keep the same pasted cell for the square and the obstruction arrow.

  obtain ⟨sq, ha, hk, hl, hw⟩ := hcart.exists_square
  let e_i (idx : ι) := pieceSquareCell p p g.left (j_i idx).left (j'_i idx).left
    (g_i idx).left iB.left e (twoFibreProductComm.{0, 1} (j_i idx).left g.left)
  have hCartPiece (idx : ι) : HodgeAtoms.IsTwoCartesianWithCell (p_i idx).left iB.left
      (g_i idx).left (p'_i idx).left (e_i idx) := by
    obtain ⟨Q, a, k, l, w⟩ := forgettingPieceSquareCell p iB.left g p e sq ha hk hl hw (j_i idx)
    exact HodgeAtoms.IsTwoCartesianWithCell.of_square Q a k l w
  choose pot'_i hRanks hComp hPull using fun idx =>
    relabelPieceArrow (hP' := (hPiece' idx).1) old.pot old.pot g.left
      (j_i idx).left (j'_i idx).left (g_i idx).left iB.left e
      (twoFibreProductComm.{0, 1} (j_i idx).left g.left)
      (isRepresentableWith_etale_of_representableOpenImmersion
        (representableOpenImmersion_twoFibreProductSnd (j_i idx) (partition.isOpen idx) g))
      (pot_i idx) hCompat (hSpecOld idx).1.some
  let w'_i (idx : ι) := (relativeBehrendFantechiConePresentation (hPiece' idx) old.hB_dim
    (p'_i idx) (pot'_i idx) ((pot'_i idx).coneHypotheses_of_hasRanks
      (hPiece' idx) old.hB_dim (p'_i idx)
      (hRanks idx (r₁ idx) (r₀ idx) (hConeOldInit idx).geometry.ranks))).some
  have hSumOld : ∀ k : ℤ,
      virtualFundamentalClass Y n β k =
        ∑ idx : ι,
          chowProperPushforward ℂ k (hPiece idx) hM (j_i idx) (hProper idx)
            (if hk : ((n : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ) = k then
              rationalChowReindex hk
                (behrendFantechiVirtualClass (hPiece idx) old.hB_dim (p_i idx)
                  (pot_i idx) (hConeOldInit idx))
            else 0) := by
    intro k
    rw [hzOldEq, hRuleOld ι partition hPiece hProper r₁ r₀ pot_i hConeOldInit (fun idx => (hSpecOld idx).1) k]
    refine Finset.sum_congr rfl fun idx _ => ?_
    congr 1
  obtain ⟨A, s, _hApiece, hAspec⟩ := forgettingInversePartition g partition
  let L_i (idx : ι) : StackOver (Spec (.of ℂ)) := (A.piece idx).toStackOver M
  let kL_i (idx : ι) : StackOver.Hom (L_i idx) M := (A.piece idx).inclusionOver M
  choose hL hsProper hsFlat hsPure using fun idx => (hAspec idx).2.2 (hPiece' idx)
  have hProperL (idx : ι) : IsProperMorphismDMStacks (hL idx) hM (kL_i idx) :=
    dmStacks_iso_transfer_proper (hL idx) hM (hAspec idx).2.1.some
      (dmStackProperComposition (hL idx) (hPiece' idx) hM (s idx) (j'_i idx)
        (hsProper idx) (hProper' idx))
  let pL_i (idx : ι) : StackOver.Hom (L_i idx) ⟨B, old.b⟩ :=
    StackOver.Hom.mk' ((kL_i idx).left.vcomp p) (fun T x =>
      (congrArg (fun f : StackInGroupoids.Hom M.X B =>
        (⟨B, old.b⟩ : StackOver (Spec (.of ℂ))).str ((f.app (.mk (op T))).toFunctor.obj
          (((kL_i idx).left.app (.mk (op T))).toFunctor.obj x)))
        old.hpOver.symm).trans
      ((StackOver.Hom.str_app old.pOver T _).trans
        (StackOver.Hom.str_app (kL_i idx) T x)))
  choose D_i v_i hPullD hPushD using fun idx =>
    forgettingEquivSum hM (hPiece' idx) (hL idx) old.hB_dim p
      (j'_i idx) (kL_i idx) (s idx) (p'_i idx).w (pL_i idx).w
      (hAspec idx).1 (hsProper idx) (hsFlat idx) (hsPure idx)
      (isRepresentableWith_etale_of_representableOpenImmersion (A.isOpen idx))
      (hAspec idx).2.1.some old.pot (pot'_i idx) (hPull idx).some (w'_i idx)
  have hSumNew : ∀ k : ℤ,
      virtualFundamentalClass Y n β k =
        ∑ idx : ι,
          chowProperPushforward ℂ k (hPiece' idx) hM (j'_i idx) (hProper' idx)
            (if hk : ((n : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ) = k then
              rationalChowReindex hk
                (behrendFantechiVirtualClass (hPiece' idx) old.hB_dim (p'_i idx)
                  (pot'_i idx) (w'_i idx))
            else 0) := by
    intro k
    rw [hzOldEq, hRuleOld ι A hL hProperL r₁ r₀ D_i v_i hPullD k]
    refine Finset.sum_congr rfl fun idx _ => ?_
    split_ifs with hk
    · subst hk
      rw [rationalChowReindex_rfl]
      have hComp := chowProperPushforward_comp_eq_of_iso (hL idx) (hPiece' idx) hM
        (s idx) (j'_i idx) (kL_i idx) (hsProper idx) (hProper' idx) (hProperL idx)
        (hAspec idx).2.1 (((n : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ))
      change chowProperPushforward ℂ _ (hL idx) hM (kL_i idx) (hProperL idx)
          (behrendFantechiVirtualClass (hL idx) old.hB_dim (pL_i idx) (D_i idx) (v_i idx)) = _
      rw [hComp, LinearMap.comp_apply]
      exact congrArg _ (hPushD idx)
    · simp only [map_zero]
  rw [hpo]
  exact ⟨ι, hFin, partition, hPiece, hProper, hPiece', hProper', fun i => (hGeom i).1,
    fun i => (hGeom i).2, r₁, r₀, pot_i, pot'_i, e_i, hConeOldInit, w'_i,
    fun i => ⟨hCartPiece i, hComp i⟩, hSumOld, hSumNew⟩

end HodgeAtoms.Stack
