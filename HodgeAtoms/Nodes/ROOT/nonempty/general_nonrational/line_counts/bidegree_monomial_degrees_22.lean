module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.cut_r

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_o1_zero_trivial
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.trivial
import TauCeti.AlgebraicGeometry.Chow.PointCycle
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow.pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_monomial_degree_public.bidegreeMonomialDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.cut_l
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.hW_int
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.iso
import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

open BidegProj ChernOperators

/-- The monomial degrees on `P² × P²`: only `x²y²` survives (`x³ = 0` and `y³ = 0` there) and has
degree one, while `x³y` and `xy³` vanish. -/
@[blueprint "bidegree_monomial_degrees_22"]
theorem bidegreeMonomialDegrees22 :
    bidegreeMonomialDegree 2 2 3 1 rfl = 0 ∧
      bidegreeMonomialDegree 2 2 2 2 rfl = 1 ∧
      bidegreeMonomialDegree 2 2 1 3 rfl = 0 := by
  classical
  let fund (a b : ℕ) : ChowGroup (W a b) ((a + b : ℕ) : ℤ) :=
    cycleClass (Chow.closedSubschemeCycle (𝟙 (W a b)) _)
  have hPoint : (Chow.properDegreeOfZeroCycles ℂ (W 0 0)).1 (fund 0 0) = 1 := by
    obtain ⟨s, hs, _⟩ := isOpen_univ.isLocallyClosed.exists_rationalPoint_mem
      (W 0 0 ↘ Spec (.of ℂ)) ⟨genericPoint (W 0 0), Set.mem_univ _⟩
    let basePoint : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
    have hGeneric : s basePoint = genericPoint (W 0 0) := by
      by_contra hne
      have hDim := Specializes.one_le_topologicalKrullDim_of_ne
        (genericPoint_specializes (s basePoint)) (Ne.symm hne)
      rw [hW_dim 0 0] at hDim
      norm_num at hDim
    have hDegree : (Chow.properDegreeOfZeroCycles ℂ (W 0 0)).1 (fund 0 0) =
        cyclesDegree ℂ (W 0 0) (Chow.closedSubschemeCycle (𝟙 (W 0 0)) ((0 : ℕ) : ℤ)) := by
      exact Chow.properDegreeOfZeroCycles_cycleClass ℂ (W 0 0)
        (Chow.closedSubschemeCycle (𝟙 (W 0 0)) ((0 : ℕ) : ℤ))
    have hResidue := residueDegree_eq_one_of_section hs basePoint
    rw [hDegree, hFundSingle 0 (hW_dim 0 0), cyclesDegree_single, ← hGeneric,
      hResidue, Nat.cast_one, one_mul]
  have := (H1k 2 2).property
  have := (H2k 2 2).property
  have := (H1k 2 1).property
  have := (H2k 2 1).property
  have := (H1k 1 1).property
  have := (H1k 0 1).property
  have := (H1k 2 0).property
  have := (H2k 2 0).property
  obtain ⟨e⟩ := standardProjectiveO1ZeroTrivializationCheck
  let trivialize {Z : Scheme} (π : Z ⟶ (P 0).left) :
      ((InvertibleSheaf.pullback π).obj (O1k 0)).obj ≅ (InvertibleSheaf.trivial Z).obj :=
    (Scheme.Modules.pullback π).mapIso e.symm ≪≫ Scheme.Modules.pullbackObjUnitIso π ≪≫
      (InvertibleSheaf.trivialObjIsoUnit Z).symm
  have hLeftTrivial : chernCapPow ℂ (H1k 0 1).obj 1 0 (fund 0 1) = 0 := by
    have := (InvertibleSheaf.trivial (W 0 1)).property
    rw [chernCapPow_succ_apply, chernCapPow_zero_apply]
    change Chow.ChowGroup.chernCap ℂ (H1k 0 1).obj (n := 0) (fund 0 1) = 0
    rw [Chow.ChowGroup.chernCap_iso ℂ _ _ (trivialize (pullback.fst _ _)),
      Chow.ChowGroup.chernCap_trivial]
  have hRightTrivial : chernCapPow ℂ (H2k 2 0).obj 1 1 (fund 2 0) = 0 := by
    have := (InvertibleSheaf.trivial (W 2 0)).property
    rw [chernCapPow_succ_apply, chernCapPow_zero_apply]
    change Chow.ChowGroup.chernCap ℂ (H2k 2 0).obj (n := 1) (fund 2 0) = 0
    rw [Chow.ChowGroup.chernCap_iso ℂ _ _ (trivialize (pullback.snd _ _)),
      Chow.ChowGroup.chernCap_trivial]
  have hLeftOvercut : bidegreeMonomialDegree 2 2 3 1 rfl = 0 := by
    rw [bidegreeMonomialDegree_def]
    change (Chow.properDegreeOfZeroCycles ℂ (W 2 2)).1
      (monoCap ℂ (W 2 2) (H1k 2 2).obj (H2k 2 2).obj 3 1 (fund 2 2)) = 0
    rw [monoCap_def]
    change (Chow.properDegreeOfZeroCycles ℂ (W 2 2)).1
      (chernCapPow ℂ (H1k 2 2).obj 3 0 (chernCapPow ℂ (H2k 2 2).obj 1 3 (fund 2 2))) = 0
    have hRight : chernCapPow ℂ (H2k 2 2).obj 1 3 (fund 2 2) =
        ChowGroup.pushforward (ιR 2 1) (fund 2 1) := by
      rw [chernCapPow_succ_apply, chernCapPow_zero_apply]
      exact hCutR 2 1
    have hLeft : chernCapPow ℂ (H1k 2 1).obj 3 0 (fund 2 1) = 0 := by
      rw [chernCapPow_succ_apply]
      change chernCapPow ℂ (H1k 2 1).obj 2 0
        (Chow.ChowGroup.chernCap ℂ (H1k 2 1).obj (n := 2) (fund 2 1)) = 0
      erw [hCutL 1 1]
      rw [chernCapPow_pushforward ℂ (ιL 1 1) (H1k 2 1) (H1k 1 1) (hιL_H1 1 1),
        chernCapPow_succ_apply]
      change ChowGroup.pushforward (ιL 1 1) (chernCapPow ℂ (H1k 1 1).obj 1 0
        (Chow.ChowGroup.chernCap ℂ (H1k 1 1).obj (n := 1) (fund 1 1))) = 0
      erw [hCutL 0 1]
      rw [chernCapPow_pushforward ℂ (ιL 0 1) (H1k 1 1) (H1k 0 1) (hιL_H1 0 1),
        hLeftTrivial, map_zero, map_zero]
    rw [hRight, chernCapPow_pushforward ℂ (ιR 2 1) (H1k 2 2) (H1k 2 1) (hιR_H1 2 1),
      hLeft, map_zero, map_zero]
  have hTop : bidegreeMonomialDegree 2 2 2 2 rfl = 1 := by
    rw [bidegreeMonomialDegree_def]
    change (Chow.properDegreeOfZeroCycles ℂ (W 2 2)).1
      (monoCap ℂ (W 2 2) (H1k 2 2).obj (H2k 2 2).obj 2 2 (fund 2 2)) = 1
    rw [monoCap_def]
    change (Chow.properDegreeOfZeroCycles ℂ (W 2 2)).1
      (chernCapPow ℂ (H1k 2 2).obj 2 0 (chernCapPow ℂ (H2k 2 2).obj 2 2 (fund 2 2))) = 1
    obtain ⟨j, hjClosed, hjOver, ⟨hjLeft⟩, _, hj⟩ := hCutR_pow 2 0 2
    have := hjClosed
    have := hjOver
    change chernCapPow ℂ (H2k 2 2).obj 2 2 (fund 2 2) =
      ChowGroup.pushforward j (fund 2 0) at hj
    rw [hj, chernCapPow_pushforward ℂ j (H1k 2 2) (H1k 2 0) hjLeft, hDegPush]
    obtain ⟨i, hiClosed, hiOver, _, _, hi⟩ := hCutL_pow 0 0 2
    have := hiClosed
    have := hiOver
    change chernCapPow ℂ (H1k 2 0).obj 2 0 (fund 2 0) =
      ChowGroup.pushforward i (fund 0 0) at hi
    rw [hi, hDegPush, hPoint]
  have hRightOvercut : bidegreeMonomialDegree 2 2 1 3 rfl = 0 := by
    rw [bidegreeMonomialDegree_def]
    change (Chow.properDegreeOfZeroCycles ℂ (W 2 2)).1
      (monoCap ℂ (W 2 2) (H1k 2 2).obj (H2k 2 2).obj 1 3 (fund 2 2)) = 0
    rw [monoCap_def]
    change (Chow.properDegreeOfZeroCycles ℂ (W 2 2)).1
      (chernCapPow ℂ (H1k 2 2).obj 1 0 (chernCapPow ℂ (H2k 2 2).obj 3 1 (fund 2 2))) = 0
    have hRight : chernCapPow ℂ (H2k 2 2).obj 3 1 (fund 2 2) = 0 := by
      rw [chernCapPow_succ_apply]
      change chernCapPow ℂ (H2k 2 2).obj 2 1
        (Chow.ChowGroup.chernCap ℂ (H2k 2 2).obj (n := 3) (fund 2 2)) = 0
      erw [hCutR 2 1]
      rw [chernCapPow_pushforward ℂ (ιR 2 1) (H2k 2 2) (H2k 2 1) (hιR_H2 2 1),
        chernCapPow_succ_apply]
      change ChowGroup.pushforward (ιR 2 1) (chernCapPow ℂ (H2k 2 1).obj 1 1
        (Chow.ChowGroup.chernCap ℂ (H2k 2 1).obj (n := 2) (fund 2 1))) = 0
      erw [hCutR 2 0]
      rw [chernCapPow_pushforward ℂ (ιR 2 0) (H2k 2 1) (H2k 2 0) (hιR_H2 2 0),
        hRightTrivial, map_zero, map_zero]
    rw [hRight, map_zero, map_zero]
  exact ⟨hLeftOvercut, hTop, hRightOvercut⟩

end HodgeAtoms
