module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection

import HodgeAtoms.Nodes.«def».first_chern_cap_operator.iso
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow.pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow.comm
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Power
import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.cut_r
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BidegProj

open HodgeAtoms.LineIncidence

open Classical

end BidegProj

end

public noncomputable section

open BidegProj in
/-- Projecting the fourfold bidegree intersection class on `ℙ⁵_ℂ × ℙ⁵_ℂ` against
`c₁(pr₁^* 𝒪(1))^(5-a) ∩ c₁(pr₂^* 𝒪(1))^(5-b)` computes `bidegreeTopIntersection a b hab` on
`ℙᵃ_ℂ × ℙᵇ_ℂ`. -/
@[blueprint "incidence_correlator_count_bidegree_projection"]
theorem incidence_correlator_count_bidegree_projection (a b : ℕ) (hab : a + b = 4) :
    let P5 := (standardProjectiveO1 5).1
    let O1 := (standardProjectiveO1 5).2
    let W55 := pullback P5.hom P5.hom
    letI : W55.Over (Spec (CommRingCat.of ℂ)) := ⟨pullback.fst P5.hom P5.hom ≫ P5.hom⟩
    haveI : IsProper (W55 ↘ Spec (CommRingCat.of ℂ)) := standardProjectivePair_isProper 5 5
    haveI : IsLocallyNoetherian W55 :=
      LocallyOfFiniteType.isLocallyNoetherian (W55 ↘ Spec (CommRingCat.of ℂ))
    let H1 : InvertibleSheaf W55 := (InvertibleSheaf.pullback (pullback.fst P5.hom P5.hom)).obj O1
    let H2 : InvertibleSheaf W55 := (InvertibleSheaf.pullback (pullback.snd P5.hom P5.hom)).obj O1
    let bundle : ℕ → ℕ → InvertibleSheaf W55 :=
      fun i j => bidegreeLineBundle (Spec (CommRingCat.of ℂ)) P5 P5 O1 O1 i j
    let cap (i j : ℕ) {n : ℤ} : ChowGroup W55 (n + 1) →+ ChowGroup W55 n :=
      haveI := (bundle i j).property
      HodgeAtoms.Chow.ChowGroup.chernCap ℂ (bundle i j).obj
    let fund : ChowGroup W55 ((9 : ℤ) + 1) :=
      cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W55) ((9 : ℤ) + 1))
    let αCI : ChowGroup W55 6 :=
      cap 3 0 (n := 6) (cap 2 1 (n := 7) (cap 1 2 (n := 8) (cap 0 3 (n := 9) fund)))
    haveI := H1.property
    haveI := H2.property
    let z0 : ChowGroup W55 0 :=
      ChernOperators.chernCapPow ℂ H1.obj (5 - a) 0
        (Eq.mp (congrArg (ChowGroup W55) (by omega : (5 - a : ℤ) = 0 + ((5 - a : ℕ) : ℤ)))
          (ChernOperators.chernCapPow ℂ H2.obj (5 - b) (5 - a : ℤ)
            (Eq.mp (congrArg (ChowGroup W55) (by omega : (6 : ℤ) = (5 - a : ℤ) + ((5 - b : ℕ) : ℤ)))
              αCI)))
    (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ W55).1 z0 = bidegreeTopIntersection a b hab := by
  classical
  intro P5 O1 W55 H1 H2 bundle cap fund αCI z0
  -- Step A: Obtain the composed closed immersion `g : W a b ⟶ W 5 5` with
  -- `H1^{5-a} ∩ H2^{5-b} ∩ [W 5 5]_10 = g_* [W a b]_4`!
  have ha5 : a + (5 - a) = 5 := by omega
  have hb5 : b + (5 - b) = 5 := by omega
  obtain ⟨fR0, hfR0C, hfR0O, ⟨eR0_1⟩, ⟨eR0_2⟩, hR0⟩ := hCutR_pow 5 b (5 - b)
  obtain ⟨fL0, hfL0C, hfL0O, ⟨eL0_1⟩, ⟨eL0_2⟩, hL0⟩ := hCutL_pow a b (5 - a)
  -- Transport `fR0` along `hb5 : b + (5 - b) = 5` and `fL0` along `ha5 : a + (5 - a) = 5`!
  have hGen : ∃ (g : W a b ⟶ W55) (_ : IsClosedImmersion g) (_ : g.IsOver (Spec (CommRingCat.of ℂ))),
      Nonempty ((InvertibleSheaf.pullback g).obj H1 ≅ H1k a b) ∧
      Nonempty ((InvertibleSheaf.pullback g).obj H2 ≅ H2k a b) ∧
      ChernOperators.chernCapPow ℂ H1.obj (5 - a) 4
          (Eq.mp (congrArg (ChowGroup W55) (by omega : (9 - a : ℤ) = 4 + ((5 - a : ℕ) : ℤ)))
            (ChernOperators.chernCapPow ℂ H2.obj (5 - b) (9 - a : ℤ)
              (Eq.mp (congrArg (ChowGroup W55) (by omega : ((9 : ℤ) + 1) = (9 - a : ℤ) + ((5 - b : ℕ) : ℤ)))
                fund))) =
        ChowGroup.pushforward g
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W a b)) ((3 : ℤ) + 1))) := by
    have hTransR : ∀ (N : ℕ) (hN : N = b + (5 - b)),
        ∃ (gR : W 5 b ⟶ W 5 N) (_ : IsClosedImmersion gR) (_ : gR.IsOver (Spec (CommRingCat.of ℂ))),
          Nonempty ((InvertibleSheaf.pullback gR).obj (H1k 5 N) ≅ H1k 5 b) ∧
          Nonempty ((InvertibleSheaf.pullback gR).obj (H2k 5 N) ≅ H2k 5 b) ∧
          (haveI := (H2k 5 N).property
          ChernOperators.chernCapPow ℂ (H2k 5 N).obj (5 - b) ((5 + b : ℕ) : ℤ)
              (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 5 N))
                (((5 + b : ℕ) : ℤ) + ((5 - b : ℕ) : ℤ)))) =
            ChowGroup.pushforward gR
              (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 5 b)) ((5 + b : ℕ) : ℤ)))) := by
      rintro _ rfl; exact ⟨fR0, hfR0C, hfR0O, ⟨eR0_1⟩, ⟨eR0_2⟩, hR0⟩
    obtain ⟨gR, hgRC, hgRO, ⟨eR1⟩, ⟨eR2⟩, hR⟩ := hTransR 5 hb5.symm
    have hTransL : ∀ (M : ℕ) (hM : M = a + (5 - a)),
        ∃ (gL : W a b ⟶ W M b) (_ : IsClosedImmersion gL) (_ : gL.IsOver (Spec (CommRingCat.of ℂ))),
          Nonempty ((InvertibleSheaf.pullback gL).obj (H1k M b) ≅ H1k a b) ∧
          Nonempty ((InvertibleSheaf.pullback gL).obj (H2k M b) ≅ H2k a b) ∧
          (haveI := (H1k M b).property
          ChernOperators.chernCapPow ℂ (H1k M b).obj (5 - a) ((a + b : ℕ) : ℤ)
              (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W M b))
                (((a + b : ℕ) : ℤ) + ((5 - a : ℕ) : ℤ)))) =
            ChowGroup.pushforward gL
              (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W a b)) ((a + b : ℕ) : ℤ)))) := by
      rintro _ rfl; exact ⟨fL0, hfL0C, hfL0O, ⟨eL0_1⟩, ⟨eL0_2⟩, hL0⟩
    obtain ⟨gL, hgLC, hgLO, ⟨eL1⟩, ⟨eL2⟩, hL⟩ := hTransL 5 ha5.symm
    have : IsClosedImmersion gR := hgRC
    have : gR.IsOver (Spec (CommRingCat.of ℂ)) := hgRO
    have : IsClosedImmersion gL := hgLC
    have : gL.IsOver (Spec (CommRingCat.of ℂ)) := hgLO
    refine ⟨gL ≫ gR, inferInstance, inferInstance,
      ⟨(InvertibleSheaf.pullbackComp gL gR).symm.app _ ≪≫ (InvertibleSheaf.pullback gL).mapIso eR1 ≪≫ eL1⟩,
      ⟨(InvertibleSheaf.pullbackComp gL gR).symm.app _ ≪≫ (InvertibleSheaf.pullback gL).mapIso eR2 ≪≫ eL2⟩, ?_⟩
    have hR' : ChernOperators.chernCapPow ℂ H2.obj (5 - b) (9 - a : ℤ)
        (Eq.mp (congrArg (ChowGroup W55) (by omega : ((9 : ℤ) + 1) = (9 - a : ℤ) + ((5 - b : ℕ) : ℤ)))
          fund) =
        ChowGroup.pushforward gR
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 5 b)) (9 - a : ℤ))) := by
      have hk : ((5 + b : ℕ) : ℤ) = (9 - a : ℤ) := by omega
      have hgen : ∀ (k1 k2 : ℤ) (h12 : k1 = k2) (h10 : ((9 : ℤ) + 1) = k1 + ((5 - b : ℕ) : ℤ)),
          ChernOperators.chernCapPow ℂ H2.obj (5 - b) k1
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W55) (k1 + ((5 - b : ℕ) : ℤ)))) =
          ChowGroup.pushforward gR
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 5 b)) k1)) →
          ChernOperators.chernCapPow ℂ H2.obj (5 - b) k2
            (Eq.mp (congrArg (ChowGroup W55) (h12 ▸ h10)) fund) =
          ChowGroup.pushforward gR
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 5 b)) k2)) := by
        rintro k1 _ rfl h10 hEq
        have hF : Eq.mp (congrArg (ChowGroup W55) h10) fund =
            cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W55) (k1 + ((5 - b : ℕ) : ℤ))) := by
          have : ∀ (u v : ℤ) (huv : u = v),
              Eq.mp (congrArg (ChowGroup W55) huv)
                (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W55) u)) =
              cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W55) v) := by
            rintro u _ rfl; rfl
          exact this _ _ h10
        rw [hF]; exact hEq
      exact hgen _ _ hk (by omega) hR
    rw [hR']
    have hMpPush : ∀ (u v : ℤ) (huv : u = v) (x : ChowGroup (W 5 b) u),
        Eq.mp (congrArg (ChowGroup W55) huv) (ChowGroup.pushforward gR x) =
          ChowGroup.pushforward gR (Eq.mp (congrArg (ChowGroup (W 5 b)) huv) x) := by
      rintro u _ rfl x; rfl
    rw [hMpPush _ _ (by omega), ChernOperators.chernCapPow_pushforward ℂ gR H1 (H1k 5 b) eR1 (5 - a) 4]
    have hL' : ChernOperators.chernCapPow ℂ (H1k 5 b).obj (5 - a) 4
        (Eq.mp (congrArg (ChowGroup (W 5 b)) (by omega : (9 - a : ℤ) = 4 + ((5 - a : ℕ) : ℤ)))
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 5 b)) (9 - a : ℤ)))) =
        ChowGroup.pushforward gL
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W a b)) ((3 : ℤ) + 1))) := by
      have hk : ((a + b : ℕ) : ℤ) = 4 := by omega
      have hgen : ∀ (k1 k2 : ℤ) (h12 : k1 = k2) (h9 : (9 - a : ℤ) = k1 + ((5 - a : ℕ) : ℤ)),
          ChernOperators.chernCapPow ℂ (H1k 5 b).obj (5 - a) k1
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 5 b)) (k1 + ((5 - a : ℕ) : ℤ)))) =
          ChowGroup.pushforward gL
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W a b)) k1)) →
          ChernOperators.chernCapPow ℂ (H1k 5 b).obj (5 - a) k2
            (Eq.mp (congrArg (ChowGroup (W 5 b)) (h12 ▸ h9))
              (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 5 b)) (9 - a : ℤ)))) =
          ChowGroup.pushforward gL
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W a b)) k2)) := by
        rintro k1 _ rfl h9 hEq
        have hF : Eq.mp (congrArg (ChowGroup (W 5 b)) h9)
              (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 5 b)) (9 - a : ℤ))) =
            cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 5 b)) (k1 + ((5 - a : ℕ) : ℤ))) := by
          have : ∀ (u v : ℤ) (huv : u = v),
              Eq.mp (congrArg (ChowGroup (W 5 b)) huv)
                (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 5 b)) u)) =
              cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 5 b)) v) := by
            rintro u _ rfl; rfl
          exact this _ _ h9
        rw [hF]; exact hEq
      exact hgen _ _ hk (by omega) hL
    rw [hL', pushforward_comp_apply]
  -- Step B: Commute the 4 bidegree caps past `H1^{5-a}` and `H2^{5-b}`, substitute `hGen`,
  -- pull back the 4 bidegree bundles along `g`, and apply `hDegPush g`!
  obtain ⟨g, hgC, hgO, ⟨eg1⟩, ⟨eg2⟩, hgEq⟩ := hGen
  have : IsClosedImmersion g := hgC
  have : g.IsOver (Spec (CommRingCat.of ℂ)) := hgO
  -- Commute all 4 `cap`s out of `z0`:
  have hz0_comm : z0 =
      cap 3 0 (n := 0) (cap 2 1 (n := 1) (cap 1 2 (n := 2) (cap 0 3 (n := 3)
        (ChernOperators.chernCapPow ℂ H1.obj (5 - a) 4
          (Eq.mp (congrArg (ChowGroup W55) (by omega : (9 - a : ℤ) = 4 + ((5 - a : ℕ) : ℤ)))
            (ChernOperators.chernCapPow ℂ H2.obj (5 - b) (9 - a : ℤ)
              (Eq.mp (congrArg (ChowGroup W55) (by omega : ((9 : ℤ) + 1) = (9 - a : ℤ) + ((5 - b : ℕ) : ℤ)))
                fund))))))) := by
    have hStepComm : ∀ (M : W55.Modules) [SheafOfModules.isInvertible W55 M]
        (r : ℕ) (k : ℤ) (N : W55.Modules) [SheafOfModules.isInvertible W55 N]
        (s : ℤ) (hs1 : s = k + r) (hs2 : s + 1 = (k + 1) + r) (β : ChowGroup W55 (s + 1)),
        ChernOperators.chernCapPow ℂ M r k
          (Eq.mp (congrArg (ChowGroup W55) hs1) (HodgeAtoms.Chow.ChowGroup.chernCap ℂ N (n := s) β)) =
        HodgeAtoms.Chow.ChowGroup.chernCap ℂ N (n := k)
          (ChernOperators.chernCapPow ℂ M r (k + 1) (Eq.mp (congrArg (ChowGroup W55) hs2) β)) := by
      intro M _ r k N _ s hs1 hs2 β
      have hgen : ∀ (s' : ℤ) (h : s' = k + r) (x : ChowGroup W55 (s' + 1)),
          ChernOperators.chernCapPow ℂ M r k
            (Eq.mp (congrArg (ChowGroup W55) h) (HodgeAtoms.Chow.ChowGroup.chernCap ℂ N (n := s') x)) =
          HodgeAtoms.Chow.ChowGroup.chernCap ℂ N (n := k)
            (ChernOperators.chernCapPow ℂ M r (k + 1)
              (Eq.mp (congrArg (ChowGroup W55) (by omega : s' + 1 = (k + 1) + r)) x)) := by
        rintro _ rfl x
        have hp := ChernOperators.chernCapPow_chernCap_comm ℂ M N r k
          (Eq.mp (congrArg (ChowGroup W55) (by ring : (k + r) + 1 = (k + 1) + r)) x)
        simpa using hp
      exact hgen s hs1 β
    dsimp only [z0, αCI]
    -- Push `cap 3 0`, `cap 2 1`, `cap 1 2`, `cap 0 3` through `H2^{5-b}` first, then through `H1^{5-a}`!
    haveI := (bundle 3 0).property
    haveI := (bundle 2 1).property
    haveI := (bundle 1 2).property
    haveI := (bundle 0 3).property
    rw [hStepComm H2.obj (5 - b) (5 - a : ℤ) (bundle 3 0).obj 6 (by omega) (by omega)]
    rw [hStepComm H2.obj (5 - b) ((5 - a : ℤ) + 1) (bundle 2 1).obj 7 (by omega) (by omega)]
    rw [hStepComm H2.obj (5 - b) (((5 - a : ℤ) + 1) + 1) (bundle 1 2).obj 8 (by omega) (by omega)]
    rw [hStepComm H2.obj (5 - b) ((((5 - a : ℤ) + 1) + 1) + 1) (bundle 0 3).obj 9 (by omega) (by omega)]
    rw [hStepComm H1.obj (5 - a) 0 (bundle 3 0).obj (5 - a : ℤ) (by omega) (by omega)]
    rw [hStepComm H1.obj (5 - a) (0 + 1) (bundle 2 1).obj ((5 - a : ℤ) + 1) (by omega) (by omega)]
    rw [hStepComm H1.obj (5 - a) ((0 + 1) + 1) (bundle 1 2).obj (((5 - a : ℤ) + 1) + 1) (by omega) (by omega)]
    rw [hStepComm H1.obj (5 - a) (((0 + 1) + 1) + 1) (bundle 0 3).obj ((((5 - a : ℤ) + 1) + 1) + 1) (by omega) (by omega)]
    congr 4
    have hCastEq : ∀ (k1 k2 : ℤ) (h12 : k1 = k2) (hA : k1 = 4 + ((5 - a : ℕ) : ℤ))
        (hB : ((9 : ℤ) + 1) = k1 + ((5 - b : ℕ) : ℤ)),
        ChernOperators.chernCapPow ℂ H1.obj (5 - a) 4
          (Eq.mp (congrArg (ChowGroup W55) (h12 ▸ hA))
            (ChernOperators.chernCapPow ℂ H2.obj (5 - b) k2
              (Eq.mp (congrArg (ChowGroup W55) (h12 ▸ hB)) fund))) =
        ChernOperators.chernCapPow ℂ H1.obj (5 - a) 4
          (Eq.mp (congrArg (ChowGroup W55) hA)
            (ChernOperators.chernCapPow ℂ H2.obj (5 - b) k1
              (Eq.mp (congrArg (ChowGroup W55) hB) fund))) := by
      rintro k1 _ rfl hA hB; rfl
    exact hCastEq (9 - a : ℤ) ((((5 - a : ℤ) + 1) + 1) + 1 + 1) (by omega) (by omega) (by omega)
  rw [hz0_comm, hgEq]
  have hCapPull (i j : ℕ) {k : ℤ} (β : ChowGroup (W a b) (k + 1)) :
      cap i j (n := k) (ChowGroup.pushforward g β) =
        ChowGroup.pushforward g
          (haveI := (Bk a b i j).property
          HodgeAtoms.Chow.ChowGroup.chernCap ℂ (Bk a b i j).obj (n := k) β) := by
    haveI := (bundle i j).property
    haveI := (Bk a b i j).property
    rw [Chow.ChowGroup.chernCap_pushforward ℂ g (bundle i j).obj β]
    congr 1
    have e : (InvertibleSheaf.pullback g).obj (bundle i j) ≅ Bk a b i j := by
      simpa only [bundle, Bk, bidegreeLineBundle_def] using
        hPullBideg g H1 H2 (H1k a b) (H2k a b) eg1 eg2 i j
    exact Chow.ChowGroup.chernCap_iso ℂ ((Scheme.Modules.pullback g).obj (bundle i j).obj) (Bk a b i j).obj
      ((SheafOfModules.isInvertible (W a b)).ι.mapIso e) β
  rw [hCapPull 0 3, hCapPull 1 2, hCapPull 2 1, hCapPull 3 0, hDegPush g]

end

end HodgeAtoms
