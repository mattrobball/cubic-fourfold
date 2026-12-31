module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConeFibreProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_equiv_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_inverse_partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.slice_formula_for_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.two_fibre_product_piece_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.bf_class_flat_then_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation

public noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
/-- The slice formulas and the two compatible obstruction arrows suffice for
first-marking pullback. On each piece use the old witness supplied by the slice
formula and choose the other two independently at the same ranks. -/
theorem firstMarkingClassOfObstructionSquare
    (Y : SmoothProjectiveComplexVariety) (d_Y : ℕ)
    [SmoothOfRelativeDimension d_Y Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (g : StackOver.Hom (stableMapDMRealization Y (n + 1) β) (stableMapDMRealization Y n β))
    (hgFlat : IsFlatMorphismDMStacks g.left)
    (hgPure : IsPureRelativeDimensionDMStacks g.left 1)
    {B C B' C' : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (π : StackInGroupoids.Hom C B)
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y (n + 1) β).X B')
    (π' : StackInGroupoids.Hom C' B')
    (old : @StableMapRelativePOTData Y.scheme (Spec (.of ℂ)) Y.structureMap _ ((n : ℤ) - 3)
      (stableMapDMRealization Y n β) B C (twoFibreProductStack p π) p π
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p π) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p π)
      (twoFibreProductComm.{0, 1} p π)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p π h F))
    (new : @StableMapRelativePOTData Y.scheme (Spec (.of ℂ)) Y.structureMap _
      (((n + 1 : ℕ) : ℤ) - 3) (stableMapDMRealization Y (n + 1) β) B' C'
      (twoFibreProductStack p' π') p' π'
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p' π')
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p' π')
      (twoFibreProductComm.{0, 1} p' π')
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y (n + 1) β p' π' h F))
    (hC : SmoothAlgebraicStackOfDimension
      (⟨C, old.h⟩ : StackOver (Spec (.of ℂ))) (((n + 1 : ℕ) : ℤ) - 3))
    (πOver : StackOver.Hom (⟨C, old.h⟩ : StackOver (Spec (.of ℂ))) ⟨B, old.b⟩)
    (hπLeft : πOver.left = π)
    (hπFlat : IsRepresentableWith (HoldsViaSome @Flat) πOver.left)
    (d : StackOver.Hom (stableMapDMRealization Y (n + 1) β) ⟨C, old.h⟩)
    (i : StackOver.Hom (⟨C, old.h⟩ : StackOver (Spec (.of ℂ))) ⟨B', new.b⟩)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) i.left)
    (e : (g.left ≫ p :
      (stableMapDMRealization Y (n + 1) β).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅
      d.left ≫ π)
    (e' : ((𝟙 (stableMapDMRealization Y (n + 1) β).X :
        StackInGroupoids.Hom (stableMapDMRealization Y (n + 1) β).X
          (stableMapDMRealization Y (n + 1) β).X) ≫ p' :
      (stableMapDMRealization Y (n + 1) β).X.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅
      d.left ≫ i.left)
    (square : TwoCartesianSquare p π)
    (E : RelativePerfectObstructionTheory d.left new.hM hC.1)
    (hApex : square.apex = (stableMapDMRealization Y (n + 1) β).X.toSchPseudofunctor)
    (hFst : HEq square.fst g.left)
    (hSnd : HEq square.snd d.left)
    (hComm : HEq square.comm e)
    (hOldCompat : old.pot.IsBaseChangeCompatible E g.left π e)
    (hNewCompat : new.pot.IsBaseChangeCompatible E
      (𝟙 (stableMapDMRealization Y (n + 1) β).X) i.left e')
    (hVfcOld : ∀ z : RationalChowDegreeFamily (stableMapDMRealization Y n β).X,
      IsVirtualFundamentalClassOnSlice (U := twoFibreProductStack p π)
        Y d_Y n β (stableMapDMRealization Y n β) p π
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p π)
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p π)
        (twoFibreProductComm.{0, 1} p π)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p π h F) z →
      virtualFundamentalClass Y n β = z)
    (hVfcNew : ∀ z : RationalChowDegreeFamily (stableMapDMRealization Y (n + 1) β).X,
      IsVirtualFundamentalClassOnSlice (U := twoFibreProductStack p' π')
        Y d_Y (n + 1) β (stableMapDMRealization Y (n + 1) β) p' π'
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p' π')
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p' π')
        (twoFibreProductComm.{0, 1} p' π')
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y (n + 1) β p' π' h F) z →
      virtualFundamentalClass Y (n + 1) β = z) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let hM : IsSeparatedDMFiniteType M := ⟨old.hM, old.hSep, old.hFT⟩
    let hM' : IsSeparatedDMFiniteType M' := ⟨new.hM, new.hSep, new.hFT⟩
    ∀ k : ℤ, rationalChowFlatPullback hM' hM g hgFlat 1 hgPure k (virtualFundamentalClass Y n β k) =
      virtualFundamentalClass Y (n + 1) β (k + 1) := by
  intro M M' hM hM'
  -- Slice formulas for `old` and `new`, yielding the clopen partition and `[M]^vir`, `[M']^vir`.
  obtain ⟨⟨ι, hFin, partition, hPiece, hProper, r₁, r₀, pot_i, hConeOldInit, hSpecOld⟩,
      ⟨z_old, hSliceOld, hRuleOld⟩⟩ :=
    sliceFormulaForData (U := twoFibreProductStack p π) Y d_Y n β M rfl p π
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p π)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p π)
      (twoFibreProductComm.{0, 1} p π)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p π h F)
      ⟨p, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ old
  let _ : Fintype ι := hFin
  obtain ⟨_, ⟨z_new, hSliceNew, hRuleNew⟩⟩ :=
    sliceFormulaForData (U := twoFibreProductStack p' π') Y d_Y (n + 1) β M' rfl p' π'
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p' π')
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p' π')
      (twoFibreProductComm.{0, 1} p' π')
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y (n + 1) β p' π' h F)
      ⟨p', HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ new
  have hzOldEq : virtualFundamentalClass Y n β = z_old := hVfcOld z_old hSliceOld
  have hzNewEq : virtualFundamentalClass Y (n + 1) β = z_new := hVfcNew z_new hSliceNew
  -- Flatness, pure relative dimension 1, properness, and DM finite-type of pulled-back pieces.
  choose hPiece' hProper' hFlatPiece hPurePiece using
    fun idx => twoFibreProduct_piece_properties hM hM' (hPiece idx)
      ((partition.piece idx).inclusionOver M) g (hProper idx) hgFlat hgPure
  let j_i (idx : ι) : StackOver.Hom ((partition.piece idx).toStackOver M) M :=
    (partition.piece idx).inclusionOver M
  let M'_i (idx : ι) : StackOver (Spec (.of ℂ)) := StackOver.twoFibreProduct (j_i idx) g
  let g_i (idx : ι) : StackOver.Hom (M'_i idx) ((partition.piece idx).toStackOver M) :=
    StackOver.twoFibreProductFst (j_i idx) g
  let j'_i (idx : ι) : StackOver.Hom (M'_i idx) M' :=
    StackOver.twoFibreProductSnd (j_i idx) g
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
  let d_i (idx : ι) : StackOver.Hom (M'_i idx) ⟨C, old.h⟩ :=
    Over.homMk ((j'_i idx).left ≫ d.left :
        (M'_i idx).X.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
      ((Category.assoc (j'_i idx).left d.left old.h).trans
        ((congrArg ((j'_i idx).left ≫ ·) d.w).trans (j'_i idx).w))
  let p'_i (idx : ι) : StackOver.Hom (M'_i idx) ⟨B', new.b⟩ :=
    Over.homMk ((j'_i idx).left ≫ p' :
        (M'_i idx).X.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
      ((congrArg (fun f : StackInGroupoids.Hom M'.X B' =>
          ((j'_i idx).left ≫ f :
            (M'_i idx).X.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≫ new.b)
          new.hpOver.symm).trans
        ((Category.assoc (j'_i idx).left new.pOver.left new.b).trans
          ((congrArg ((j'_i idx).left ≫ ·) new.pOver.w).trans (j'_i idx).w)))
  -- Restrict the arrows and choose the two new witnesses at the ranks of the old one.
  have hOldCompatπ : old.pot.IsBaseChangeCompatible E g.left πOver.left (hπLeft.symm ▸ e) := by
    have hAux : ∀ (π₁ : StackInGroupoids.Hom C B) (h : π₁ = π),
        old.pot.IsBaseChangeCompatible E g.left π₁ (h.symm ▸ e) := by
      rintro _ rfl; exact hOldCompat
    exact hAux πOver.left hπLeft
  let e_i (idx : ι) :
      ((g_i idx).left ≫ (p_i idx).left :
        (M'_i idx).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅
        (d_i idx).left ≫ πOver.left :=
    pieceSquareCell p d.left g.left (j_i idx).left (j'_i idx).left
      (g_i idx).left πOver.left (hπLeft.symm ▸ e)
      (twoFibreProductComm.{0, 1} (j_i idx).left g.left)
  let e'_i (idx : ι) :
      ((𝟙 (M'_i idx).X : StackInGroupoids.Hom (M'_i idx).X (M'_i idx).X) ≫ (p'_i idx).left :
        (M'_i idx).X.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅
        (d_i idx).left ≫ i.left :=
    pieceEtaleCell p' d.left (j'_i idx).left i.left e'
  have hPieceAll : ∀ idx : ι,
      ∃ (potC : RelativePerfectObstructionTheory (d_i idx).left (hPiece' idx).1 hC.1)
        (potN : RelativePerfectObstructionTheory (p'_i idx).left (hPiece' idx).1 new.hB_dim.1)
        (sq : TwoCartesianSquare (p_i idx).left πOver.left)
        (wC : BehrendFantechiConeWitness (hPiece' idx) hC (d_i idx) potC (r₁ idx) (r₀ idx))
        (w' : BehrendFantechiConeWitness (hPiece' idx) new.hB_dim (p'_i idx) potN (r₁ idx) (r₀ idx)),
        sq.apex = (M'_i idx).X.toSchPseudofunctor ∧
        HEq sq.fst (g_i idx).left ∧
        HEq sq.snd (d_i idx).left ∧
        HEq sq.comm (e_i idx) ∧
        (pot_i idx).IsBaseChangeCompatible potC (g_i idx).left πOver.left (e_i idx) ∧
        potN.IsBaseChangeCompatible potC (𝟙 (M'_i idx).X) i.left (e'_i idx) ∧
        Nonempty (new.pot.Pullback potN (j'_i idx).left
          (𝟙 B'.toSchPseudofunctor : B'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
          (@Bicategory.rightUnitor SchPseudofunctor.{0} _
            (M'_i idx).X.toSchPseudofunctor B'.toSchPseudofunctor (p'_i idx).left).symm) := by
    intro idx
    have hSq : ∃ s : TwoCartesianSquare (p_i idx).left πOver.left,
        s.apex = (M'_i idx).X.toSchPseudofunctor ∧
        HEq s.fst (g_i idx).left ∧
        HEq s.snd (d_i idx).left ∧
        HEq s.comm (e_i idx) := by
      have hAux : ∀ (π₁ : StackInGroupoids.Hom C B) (h : π₁ = π),
          ∃ s : TwoCartesianSquare (p_i idx).left π₁,
            s.apex = (M'_i idx).X.toSchPseudofunctor ∧
            HEq s.fst (g_i idx).left ∧
            HEq s.snd (d_i idx).left ∧
            HEq s.comm (pieceSquareCell p d.left g.left (j_i idx).left (j'_i idx).left
              (g_i idx).left π₁ (h.symm ▸ e)
              (twoFibreProductComm.{0, 1} (j_i idx).left g.left)) := by
        rintro π₁ rfl
        exact forgettingPieceSquareCell p π₁ g d.left e square hApex hFst hSnd hComm (j_i idx)
      exact hAux πOver.left hπLeft
    obtain ⟨sq, hSqA, hSqF, hSqS, hSqC⟩ := hSq
    have hj'Etale : IsRepresentableWith (HoldsViaSome @Etale) (j'_i idx).left :=
      isRepresentableWith_etale_of_representableOpenImmersion
        (representableOpenImmersion_twoFibreProductSnd (j_i idx) (partition.isOpen idx) g)
    obtain ⟨potC, potN, _, _, hRanksFn, hFlatC, hEtaleC, _, hPullN⟩ :=
      forgettingPieceArrows old.pot E new.pot g.left (j_i idx).left (j'_i idx).left
        (g_i idx).left πOver.left i.left (hπLeft.symm ▸ e) e'
        (twoFibreProductComm.{0, 1} (j_i idx).left g.left)
        hj'Etale (pot_i idx) hOldCompatπ hNewCompat (hSpecOld idx).1.some
    have hRanks := hRanksFn (r₁ idx) (r₀ idx) (hConeOldInit idx).geometry.ranks
    have hConeC := potC.coneHypotheses_of_hasRanks (hPiece' idx) hC (d_i idx) hRanks.1
    have hCone' := potN.coneHypotheses_of_hasRanks (hPiece' idx) new.hB_dim (p'_i idx) hRanks.2
    obtain ⟨wC⟩ := relativeBehrendFantechiConePresentation (hPiece' idx) hC (d_i idx) potC hConeC
    obtain ⟨w'⟩ := relativeBehrendFantechiConePresentation (hPiece' idx) new.hB_dim (p'_i idx) potN hCone'
    exact ⟨potC, potN, sq, wC, w', hSqA, hSqF, hSqS, hSqC, hFlatC, hEtaleC, hPullN⟩
  choose potC_i pot'_i sq_i wC_i w'_i hPieceSpec using hPieceAll
  -- Assemble `[M]^vir` formula on `partition`.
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
  -- Inverse-image partition on `M'` and `[M']^vir` formula via `forgettingEquivSum`.
  obtain ⟨A, s, _hApiece, hAspec⟩ := forgettingInversePartition g partition
  let L_i (idx : ι) : StackOver (Spec (.of ℂ)) := (A.piece idx).toStackOver M'
  let kL_i (idx : ι) : StackOver.Hom (L_i idx) M' := (A.piece idx).inclusionOver M'
  choose hL hsProper hsFlat hsPure using fun idx => (hAspec idx).2.2 (hPiece' idx)
  have hProperL (idx : ι) : IsProperMorphismDMStacks (hL idx) hM' (kL_i idx) :=
    dmStacks_iso_transfer_proper (hL idx) hM' (hAspec idx).2.1.some
      (dmStackProperComposition (hL idx) (hPiece' idx) hM' (s idx) (j'_i idx)
        (hsProper idx) (hProper' idx))
  let pL_i (idx : ι) : StackOver.Hom (L_i idx) ⟨B', new.b⟩ :=
    StackOver.Hom.mk' ((kL_i idx).left.vcomp p') (fun T x =>
      (congrArg (fun f : StackInGroupoids.Hom M'.X B' =>
        (⟨B', new.b⟩ : StackOver (Spec (.of ℂ))).str ((f.app (.mk (op T))).toFunctor.obj
          (((kL_i idx).left.app (.mk (op T))).toFunctor.obj x)))
        new.hpOver.symm).trans
      ((StackOver.Hom.str_app new.pOver T _).trans
        (StackOver.Hom.str_app (kL_i idx) T x)))
  choose D_i v_i hPullD hPushD using fun idx =>
    forgettingEquivSum hM' (hPiece' idx) (hL idx) new.hB_dim p'
      (j'_i idx) (kL_i idx) (s idx) (p'_i idx).w (pL_i idx).w
      (hAspec idx).1 (hsProper idx) (hsFlat idx) (hsPure idx)
      (isRepresentableWith_etale_of_representableOpenImmersion (A.isOpen idx))
      (hAspec idx).2.1.some new.pot (pot'_i idx) (hPieceSpec idx).2.2.2.2.2.2.some (w'_i idx)
  have hSumNew : ∀ k : ℤ,
      virtualFundamentalClass Y (n + 1) β k =
        ∑ idx : ι,
          chowProperPushforward ℂ k (hPiece' idx) hM' (j'_i idx) (hProper' idx)
            (if hk : (((n + 1 : ℕ) : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ) = k then
              rationalChowReindex hk
                (behrendFantechiVirtualClass (hPiece' idx) new.hB_dim (p'_i idx)
                  (pot'_i idx) (w'_i idx))
            else 0) := by
    intro k
    rw [hzNewEq, hRuleNew ι A hL hProperL r₁ r₀ D_i v_i hPullD k]
    refine Finset.sum_congr rfl fun idx _ => ?_
    split_ifs with hk
    · subst hk
      rw [rationalChowReindex_rfl]
      have hComp := chowProperPushforward_comp_eq_of_iso (hL idx) (hPiece' idx) hM'
        (s idx) (j'_i idx) (kL_i idx) (hsProper idx) (hProper' idx) (hProperL idx)
        (hAspec idx).2.1 ((((n + 1 : ℕ) : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ))
      change chowProperPushforward ℂ _ (hL idx) hM' (kL_i idx) (hProperL idx)
          (behrendFantechiVirtualClass (hL idx) new.hB_dim (pL_i idx) (D_i idx) (v_i idx)) = _
      rw [hComp, LinearMap.comp_apply]
      exact congrArg _ (hPushD idx)
    · simp only [map_zero]
  intro k
  rw [hSumOld k, hSumNew (k + 1), map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hBase := flatProperBaseChange (K := ℂ) (hPiece idx) hM hM'
    (j_i idx) (hProper idx) g hgFlat 1 hgPure
    (hFlatPiece idx) (hPurePiece idx) k
  rcases hBase with ⟨hX', hp', hBC⟩
  have hApply := LinearMap.congr_fun hBC
    (if hk : ((n : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ) = k then
      rationalChowReindex hk
        (behrendFantechiVirtualClass (hPiece idx) old.hB_dim (p_i idx) (pot_i idx) (hConeOldInit idx))
    else 0)
  simp only [LinearMap.comp_apply] at hApply
  refine hApply.trans ?_
  congr 1
  by_cases hk : ((n : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ) = k
  · have hk' : (((n + 1 : ℕ) : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ) = k + 1 := by omega
    simp only [hk, hk', ↓reduceDIte]
    have hP := hPieceSpec idx
    have hFT := behrendFantechiVirtualClass_flatThenEtale
      (hPiece idx) (hPiece' idx) old.hB_dim hC new.hB_dim
      (p_i idx) (d_i idx) (p'_i idx) (g_i idx)
      πOver i (e_i idx) (e'_i idx) (sq_i idx)
      hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1
      hπFlat (hFlatPiece idx) (hPurePiece idx) hEtale (by omega)
      (pot_i idx) (potC_i idx) (pot'_i idx)
      hP.2.2.2.2.1 hP.2.2.2.2.2.1
      (hConeOldInit idx) (wC_i idx) (w'_i idx)
    subst hk
    have hRe :
        rationalChowReindex (X := (StackOver.twoFibreProduct (j_i idx) g).X) hk'
          (behrendFantechiVirtualClass (hPiece' idx) new.hB_dim (p'_i idx) (pot'_i idx) (w'_i idx)) =
        rationalChowFlatPullback (hPiece' idx) (hPiece idx)
          (g_i idx)
          (hFlatPiece idx) 1 (hPurePiece idx) _
          (behrendFantechiVirtualClass (hPiece idx) old.hB_dim (p_i idx) (pot_i idx) (hConeOldInit idx)) := by
      erw [← hFT]
      simp [rationalChowReindex]
    simpa [rationalChowReindex] using hRe.symm
  · have hk' : ¬ ((((n + 1 : ℕ) : ℤ) - 3) + (r₀ idx : ℤ) - (r₁ idx : ℤ) = k + 1) := by omega
    simp only [hk, hk', ↓reduceDIte, map_zero]

end HodgeAtoms.Stack
