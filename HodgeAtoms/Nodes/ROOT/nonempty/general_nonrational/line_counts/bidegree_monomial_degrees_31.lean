module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.cut_r
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_o1_zero_trivial
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.trivial
import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles
import TauCeti.AlgebraicGeometry.Chow.PointCycle
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow.pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_monomial_degree_public.bidegreeMonomialDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.hW_int
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.iso
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.pushforward

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

open BidegProj ChernOperators

/-- The monomial degrees on `P³ × P¹`: only `x³y` survives (`y² = 0` there) and has degree one,
while `x²y²` and `xy³` vanish. -/
@[blueprint "bidegree_monomial_degrees_31"]
theorem bidegreeMonomialDegrees31 :
    bidegreeMonomialDegree 3 1 3 1 rfl = 1 ∧
      bidegreeMonomialDegree 3 1 2 2 rfl = 0 ∧
      bidegreeMonomialDegree 3 1 1 3 rfl = 0 := by
  classical
  let fund (a b : ℕ) : ChowGroup (W a b) ((a + b : ℕ) : ℤ) :=
    cycleClass (Chow.closedSubschemeCycle (𝟙 (W a b)) _)
  have := (H1k 3 1).property
  have := (H2k 3 1).property
  have := (H1k 3 0).property
  have := (H2k 3 0).property
  have hFirst :
      Chow.ChowGroup.chernCap ℂ (H2k 3 1).obj (n := 3) (fund 3 1) =
        ChowGroup.pushforward (ιR 3 0) (fund 3 0) :=
    hCutR 3 0
  have hTwice :
      Chow.ChowGroup.chernCap ℂ (H2k 3 1).obj (n := 2)
        (Chow.ChowGroup.chernCap ℂ (H2k 3 1).obj (n := 3) (fund 3 1)) = 0 := by
    rw [hFirst, Chow.ChowGroup.chernCap_pushforward]
    obtain ⟨e⟩ := standardProjectiveO1ZeroTrivializationCheck
    let π : W 3 0 ⟶ (P 0).left := pullback.snd _ _
    let trivialization :
        ((Scheme.Modules.pullback (ιR 3 0)).obj (H2k 3 1).obj) ≅
          (InvertibleSheaf.trivial (W 3 0)).obj :=
      (SheafOfModules.isInvertible (W 3 0)).ι.mapIso (hιR_H2 3 0) ≪≫
        (Scheme.Modules.pullback π).mapIso e.symm ≪≫
        Scheme.Modules.pullbackObjUnitIso π ≪≫
        (InvertibleSheaf.trivialObjIsoUnit (W 3 0)).symm
    have := (InvertibleSheaf.trivial (W 3 0)).property
    rw [Chow.ChowGroup.chernCap_iso ℂ _ _ trivialization, Chow.ChowGroup.chernCap_trivial, map_zero]
  have hRight : chernCapPow ℂ (H2k 3 1).obj 1 3 (fund 3 1) =
      ChowGroup.pushforward (ιR 3 0) (fund 3 0) := by
    rw [chernCapPow_succ_apply, chernCapPow_zero_apply]
    exact hFirst
  have hRightTwo : chernCapPow ℂ (H2k 3 1).obj 2 2 (fund 3 1) = 0 := by
    rw [chernCapPow_succ_apply, chernCapPow_succ_apply, chernCapPow_zero_apply]
    exact hTwice
  have hRightThree : chernCapPow ℂ (H2k 3 1).obj 3 1 (fund 3 1) = 0 := by
    rw [chernCapPow_succ_apply, chernCapPow_succ_apply]
    change chernCapPow ℂ (H2k 3 1).obj 1 1
      (Chow.ChowGroup.chernCap ℂ (H2k 3 1).obj (n := 2)
        (Chow.ChowGroup.chernCap ℂ (H2k 3 1).obj (n := 3) (fund 3 1))) = 0
    rw [hTwice, map_zero]
  have hPoint : (Chow.properDegreeOfZeroCycles ℂ (W 0 0)).1 (fund 0 0) = 1 := by
    let evalAtZero : MvPolynomial (Fin 0) ℂ →+* ℂ :=
      MvPolynomial.eval₂Hom (RingHom.id ℂ) (0 : Fin 0 → ℂ)
    let fromBase : Spec (.of ℂ) ⟶ Spec (.of (MvPolynomial (Fin 0) ℂ)) :=
      Spec.map (CommRingCat.ofHom evalAtZero)
    let q := fromBase ≫ ProjectiveSpace.chart (n := 0) (R := ℂ) 0
    have hRing :
        CommRingCat.ofHom (MvPolynomial.C (σ := Fin 0) (R := ℂ)) ≫
          CommRingCat.ofHom evalAtZero = 𝟙 (CommRingCat.of ℂ) := by
      ext x : 2
      exact MvPolynomial.eval₂Hom_C _ _ x
    have hChart : q ≫ ProjectiveSpace.toSpec 0 ℂ = 𝟙 _ := by
      dsimp only [q]
      rw [Category.assoc, ProjectiveSpace.chart_toSpec]
      dsimp only [fromBase]
      rw [← Spec.map_comp, hRing, Spec.map_id]
    let qOver : Spec (.of ℂ) ⟶ (P 0).left := q
    have hq : qOver ≫ (P 0).hom = 𝟙 _ :=
      (congrArg (fun g => q ≫ g) (hToSpec 0)).trans hChart
    let s : Spec (.of ℂ) ⟶ W 0 0 := pullback.lift qOver qOver rfl
    have hs : s ≫ (W 0 0 ↘ Spec (.of ℂ)) = 𝟙 _ := by
      change s ≫ pullback.fst (P 0).hom (P 0).hom ≫ (P 0).hom = _
      dsimp only [s]
      rw [← Category.assoc, pullback.lift_fst, hq]
    let basePoint : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
    have hGeneric : s basePoint = genericPoint (W 0 0) := by
      by_contra hne
      have hDim := Specializes.one_le_topologicalKrullDim_of_ne
        (genericPoint_specializes (s basePoint)) (Ne.symm hne)
      rw [hW_dim 0 0] at hDim
      norm_num at hDim
    change (Chow.properDegreeOfZeroCycles ℂ (W 0 0)).1
      (cycleClass (Chow.closedSubschemeCycle (𝟙 (W 0 0)) 0)) = 1
    rw [Chow.properDegreeOfZeroCycles_cycleClass]
    change cyclesDegree ℂ (W 0 0)
      (Chow.closedSubschemeCycle (𝟙 (W 0 0)) ((0 : ℕ) : ℤ)) = 1
    rw [hFundSingle 0 (hW_dim 0 0)]
    have hResidue := residueDegree_eq_one_of_section hs basePoint
    rw [cyclesDegree_single, ← hGeneric, hResidue, Nat.cast_one, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [bidegreeMonomialDegree_def]
    change (Chow.properDegreeOfZeroCycles ℂ (W 3 1)).1
      (monoCap ℂ (W 3 1) (H1k 3 1).obj (H2k 3 1).obj 3 1 (fund 3 1)) = 1
    rw [monoCap_def]
    change (Chow.properDegreeOfZeroCycles ℂ (W 3 1)).1
      (chernCapPow ℂ (H1k 3 1).obj 3 0 (chernCapPow ℂ (H2k 3 1).obj 1 3 (fund 3 1))) = 1
    rw [hRight, chernCapPow_pushforward ℂ (ιR 3 0) (H1k 3 1) (H1k 3 0) (hιR_H1 3 0),
      hDegPush]
    obtain ⟨i, hiClosed, hiOver, _, _, hi⟩ := hCutL_pow 0 0 3
    have := hiClosed
    have := hiOver
    change chernCapPow ℂ (H1k 3 0).obj 3 0 (fund 3 0) =
      ChowGroup.pushforward i (fund 0 0) at hi
    rw [hi, hDegPush, hPoint]
  · rw [bidegreeMonomialDegree_def]
    change (Chow.properDegreeOfZeroCycles ℂ (W 3 1)).1
      (monoCap ℂ (W 3 1) (H1k 3 1).obj (H2k 3 1).obj 2 2 (fund 3 1)) = 0
    rw [monoCap_def]
    change (Chow.properDegreeOfZeroCycles ℂ (W 3 1)).1
      (chernCapPow ℂ (H1k 3 1).obj 2 0 (chernCapPow ℂ (H2k 3 1).obj 2 2 (fund 3 1))) = 0
    rw [hRightTwo, map_zero, map_zero]
  · rw [bidegreeMonomialDegree_def]
    change (Chow.properDegreeOfZeroCycles ℂ (W 3 1)).1
      (monoCap ℂ (W 3 1) (H1k 3 1).obj (H2k 3 1).obj 1 3 (fund 3 1)) = 0
    rw [monoCap_def]
    change (Chow.properDegreeOfZeroCycles ℂ (W 3 1)).1
      (chernCapPow ℂ (H1k 3 1).obj 1 0 (chernCapPow ℂ (H2k 3 1).obj 3 1 (fund 3 1))) = 0
    rw [hRightThree, map_zero, map_zero]

end HodgeAtoms
