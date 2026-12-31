module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.relative_perfect_obstruction_theory_base_change
import HodgeAtoms.Nodes.Concepts.relative_obstruction_flat_pullback
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change_public.behrendFantechiVirtualClass_smoothBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».stack_layer.stack_identity_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition
import HodgeAtoms.Nodes.Concepts.singleton_cone_presentation_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks

public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack



/-- Restricting a constant-rank theory to the singleton partition and pushing
its virtual class back recovers the original class. -/
theorem bigJFixed_singleton_class
    {M : StackOver (Spec (CommRingCat.of ℂ))}
    {B : TauCeti.AlgebraicGeometry.StackInGroupoids.{0}}
    {b : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of ℂ)))}
    {t : ℤ} (h : IsSeparatedDMFiniteType M)
    (hBdim : SmoothAlgebraicStackOfDimension (⟨B,b⟩ : StackOver (Spec (CommRingCat.of ℂ))) t)
    (pOver : StackOver.Hom M ⟨B,b⟩)
    (E' : RelativePerfectObstructionTheory pOver.left h.1 hBdim.1)
    {r₁ r₀ : ℕ} (hRanksE' : E'.HasRanks r₁ r₀)
    (witness : BehrendFantechiConeWitness (E := E') h hBdim pOver r₁ r₀) :
    ∃ partS : ConePresentationPartition M PUnit.{1},
    let jS := (partS.piece PUnit.unit.{1}).inclusionOver M
    let pieceOver := (partS.piece PUnit.unit.{1}).toStackOver M
    let pieceMapT : StackOver.Hom pieceOver ⟨B, b⟩ :=
      StackOver.Hom.mk' (jS.left.vcomp pOver.left) (fun T x =>
        (StackOver.Hom.str_app pOver T _).trans (StackOver.Hom.str_app jS T x))
    let pieceSquareT : ((jS.left ≫ pOver.left :
        pieceOver.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)) ≅
        pieceMapT.left ≫
          (𝟙 B : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom B B) :=
      (Bicategory.rightUnitor _).symm
    ∃ (hPieceS : IsSeparatedDMFiniteType pieceOver)
      (hjProper : IsProperMorphismDMStacks hPieceS h jS)
      (EU : RelativePerfectObstructionTheory pieceMapT.left hPieceS.1 hBdim.1)
      (witnessU : BehrendFantechiConeWitness (E := EU) hPieceS hBdim pieceMapT r₁ r₀),
      Nonempty (E'.Pullback EU jS.left (𝟙 B) pieceSquareT) ∧
      chowProperPushforward ℂ _ hPieceS h jS hjProper
        (behrendFantechiVirtualClass hPieceS hBdim pieceMapT EU witnessU) =
          behrendFantechiVirtualClass h hBdim pOver E' witness := by
  obtain ⟨hM,hSep,hFT⟩ := h
  obtain ⟨partS, hpieceEq, hjEquiv, u, huEquiv, huLeft, hjRight, hSquare⟩ :=
    exists_singleton_conePresentationPartition pOver
  let jS := (partS.piece PUnit.unit.{1}).inclusionOver M
  let pieceOver := (partS.piece PUnit.unit.{1}).toStackOver M
  let pieceMapT : StackOver.Hom pieceOver ⟨B, b⟩ :=
    StackOver.Hom.mk' (jS.left.vcomp pOver.left) (fun T x =>
      (StackOver.Hom.str_app pOver T _).trans (StackOver.Hom.str_app jS T x))
  let pieceSquareT : ((jS.left ≫ pOver.left :
      pieceOver.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)) ≅
      pieceMapT.left ≫
        (𝟙 B : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom B B) :=
    (Bicategory.rightUnitor _).symm
  have hSquareT : IsObstructionBaseChangeSquare pOver pieceMapT jS
      (𝟙 (⟨B, b⟩ : StackOver (Spec (CommRingCat.of ℂ))).toOver) pieceSquareT := hSquare
  have hSquareTcopy := hSquareT
  obtain ⟨sq, hsqApex, hsqFst, hsqSnd, hsqComm⟩ := hSquareTcopy
  have hPieceS : IsSeparatedDMFiniteType pieceOver := by
    have heq := equivalence_invariance jS hjEquiv
    have hdiag := heq.2.1.mpr ⟨hM.isAlgebraicStack, unramified_diagonal_of_dm _ hM⟩
    exact ⟨(dm_etale_atlas_criterion pieceOver.X hdiag.1).mp hdiag.2,
      heq.2.2.1.mpr hSep, heq.1.mpr hFT⟩
  obtain ⟨EU, hEUpres, hEUcompat, hEUranks⟩ :=
    RelativePerfectObstructionTheory.exists_compatibleBaseChange (hX' := hPieceS.1)
      (hB' := hBdim.1) E' jS.left
      (𝟙 B : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom B B) pieceSquareT
      sq hsqApex hsqFst hsqSnd hsqComm
      (RelativeDmCotangentPresentation.ofSmoothAtlas hPieceS.1 hBdim.1 E'.presentation.base)
  have hRanksEU : EU.HasRanks r₁ r₀ := hEUranks r₁ r₀ hRanksE'
  have hFlatId : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)
      (𝟙 B : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom B B) := by
    obtain ⟨h1, h2, hreps⟩ := stackIdentity_isRepresentableWithSmooth B
    refine ⟨h1, h2, fun T t => ?_⟩
    obtain ⟨R, ⟨π, hπ⟩⟩ := hreps T t
    have := hπ
    exact ⟨R, π, inferInstance⟩
  have hPullEU := RelativePerfectObstructionTheory.nonempty_pullback_of_flat E' EU
    jS.left (𝟙 B : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom B B) pieceSquareT
    sq hsqApex hsqFst hsqSnd hsqComm hFlatId hEUcompat
  have hConeEU := RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks
    hPieceS hBdim pieceMapT EU hRanksEU
  obtain ⟨witnessU⟩ := relativeBehrendFantechiConePresentation hPieceS hBdim pieceMapT EU hConeEU
  have hTripleM : IsDeligneMumford M.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M :=
    ⟨hM, hSep, hFT⟩
  have hTripleP : IsDeligneMumford pieceOver.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack pieceOver ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack pieceOver :=
    ⟨hPieceS.1, hPieceS.2.1, hPieceS.2.2⟩
  obtain ⟨hjProper, hjFlat, hjPure⟩ :=
    equiv_isProper_flat_pureDimensionZero hTripleP hTripleM jS hjEquiv
  obtain ⟨huProper, -, -⟩ :=
    equiv_isProper_flat_pureDimensionZero hTripleM hTripleP u huEquiv
  have hSmoothId : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (Over.Hom.left (𝟙 (⟨B, b⟩ : StackOver (Spec (CommRingCat.of ℂ))).toOver)) :=
    stackIdentity_isRepresentableWithSmooth B
  have hBFU := behrendFantechiVirtualClass_smoothBaseChange
    ⟨hM, hSep, hFT⟩ hPieceS hBdim hBdim pOver pieceMapT jS
    (𝟙 (⟨B, b⟩ : StackOver (Spec (CommRingCat.of ℂ))).toOver)
    pieceSquareT hSquareT hSmoothId hjFlat hjPure (by simp) E' EU hPullEU.some witness witnessU
  have hcompId := chowProperPushforward_comp_eq_of_iso hTripleM hTripleP hTripleM u jS
    (𝟙 M.toOver) huProper hjProper
    (dmStackProperIdentity _ hTripleM) huLeft (t + (r₀ : ℤ) - (r₁ : ℤ))
  have hidEq := (chowProperPushforward_id ℂ (t + (r₀ : ℤ) - (r₁ : ℤ)) hTripleM).2
  have hjuβ : chowProperPushforward ℂ _ hTripleP hTripleM jS hjProper
      (chowProperPushforward ℂ _ hTripleM hTripleP u huProper
        (behrendFantechiVirtualClass ⟨hM, hSep, hFT⟩ hBdim pOver E' witness)) =
      behrendFantechiVirtualClass ⟨hM, hSep, hFT⟩ hBdim pOver E' witness := by
    have h1 := LinearMap.congr_fun hcompId
      (behrendFantechiVirtualClass ⟨hM, hSep, hFT⟩ hBdim pOver E' witness)
    rw [hidEq] at h1
    simpa using h1.symm
  have hcancel := rationalChowFlatPullback_comp_pushforward_of_isEquivalence
    hTripleP hTripleM jS
    (fun T => (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff
      jS.left).mp hjEquiv T)
    hjProper hjFlat hjPure _
    (chowProperPushforward ℂ _ hTripleM hTripleP u huProper
      (behrendFantechiVirtualClass ⟨hM, hSep, hFT⟩ hBdim pOver E' witness))
  rw [hjuβ] at hcancel
  have hreindexEq : ∀ {Z : TauCeti.AlgebraicGeometry.StackInGroupoids.{0}} {m n : ℤ}
      (h1 h2 : m = n) (x : rationalChowGroup Z m),
      rationalChowReindex h1 x = rationalChowReindex h2 x := by
    intro Z m n h1 h2 x
    cases h1
    cases h2
    rfl
  refine ⟨partS,hPieceS,hjProper,EU,witnessU,hPullEU,?_⟩
  rw [← hBFU]
  have hcancel' : rationalChowReindex
        (show t + (r₀ : ℤ) - (r₁ : ℤ) + ((0 : ℕ) : ℤ) =
          t + (r₀ : ℤ) - (r₁ : ℤ) by simp)
        (rationalChowFlatPullback hPieceS ⟨hM, hSep, hFT⟩ jS hjFlat 0 hjPure _
          (behrendFantechiVirtualClass ⟨hM, hSep, hFT⟩ hBdim pOver E' witness)) =
      chowProperPushforward ℂ _ hTripleM hTripleP u huProper
        (behrendFantechiVirtualClass ⟨hM, hSep, hFT⟩ hBdim pOver E' witness) := by
    rw [hreindexEq _ (Int.add_zero _)]
    exact hcancel
  rw [hcancel']
  exact hjuβ
end HodgeAtoms.Stack
