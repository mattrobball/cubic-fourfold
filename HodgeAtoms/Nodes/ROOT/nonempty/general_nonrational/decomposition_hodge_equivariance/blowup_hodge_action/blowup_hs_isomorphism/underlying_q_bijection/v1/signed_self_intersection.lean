module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.signed_self_intersection.complex_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.tangent_class.power_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.signed_self_intersection.connected_complex_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.signed_self_intersection.orientation_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.RingTheory.GradedAlgebra.FiniteType
import TauCeti.Topology.Algebra.ConstMulAction

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open scoped BigOperators

namespace HodgeAtoms

/-- For the blow-up of a smooth connected projective complex variety along a smooth connected
center, and for any homological orientations of `D(ℂ)` and `X̃(ℂ)`, there is one nonzero rational
`s` with `j^*(j_*(p^l ∪ π^*β)) = s • (p^(l+1) ∪ π^*β)` for all degrees, all `0 ≤ l ≤ r - 2`, and
all `β`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.signed_self_intersection"]
theorem blowup_signed_self_intersection
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r)
    (hT2D : T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hSCD : SecondCountableTopology (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hCompactD : CompactSpace (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (chartD : ChartedSpace (Fin (2 * (n - 1)) → ℝ) (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (oD : @TauCeti.HomologicalOrientation
      (ComplexPoint (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))
      (Fin (2 * (n - 1)) → ℝ)
      inferInstance hT2D inferInstance inferInstance inferInstance chartD
      (2 * (n - 1)))
    (hT2B : T2Space (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (hCompactB : CompactSpace (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (chartB : ChartedSpace (Fin (2 * (n - 1 + 1)) → ℝ)
      (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (oB : @TauCeti.HomologicalOrientation
      (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))
      (Fin (2 * (n - 1 + 1)) → ℝ)
      inferInstance hT2B inferInstance inferInstance inferInstance chartB
      (2 * (n - 1 + 1)))
    :
    let _hr := hr
    let _hcodim := hcodim
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    let φOver : YB ⟶ YX := Over.homMk I.blowUpπ rfl
    let ιOver : YZ ⟶ YX := Over.homMk I.subschemeι rfl
    let jOver : YD ⟶ YB :=
      Over.homMk I.exceptionalDivisor.subschemeι (by dsimp [YB, YD])
    let πSch : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
      (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
    let πOver : YD ⟶ YZ := Over.homMk πSch (by
      dsimp [YZ, YD]
      have hπ : πSch ≫ I.subschemeι =
          I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
        simp [πSch, Scheme.IdealSheafData.exceptionalDivisor]
      calc
        πSch ≫ (I.subschemeι ≫ fX) = (πSch ≫ I.subschemeι) ≫ fX := (Category.assoc _ _ _).symm
        _ = (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ) ≫ fX := by rw [hπ]
        _ = I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX := rfl)
    let TX := TopCat.of (ComplexPoint YX)
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let TB := TopCat.of (ComplexPoint YB)
    let φTop : TB ⟶ TX := TopCat.ofHom (Point.continuousMap φOver)
    let jTop : TD ⟶ TB := TopCat.ofHom (Point.continuousMap jOver)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let E := I.exceptionalDivisor
    let hInv : E.IsInvertible := Scheme.IdealSheafData.blowUp.isInvertible_comap_π I
    let hCart : E.IsEffectiveCartier :=
      (E.isEffectiveCartier_iff).2 (fun x => by
        obtain ⟨U, hxU, g, hg, hspan⟩ := hInv x
        refine ⟨U, hxU, g, ?_, hspan⟩
        rw [isSMulRegular_iff_right_eq_zero_of_smul]
        intro y hy
        exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
    let OmD := Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf hCart
    let OD := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual OmD
    let jSch := I.exceptionalDivisor.subschemeι
    let Om1 := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback jSch).obj OD
    let O1 := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual Om1
    let p : Cohomology ℚ TD 2 :=
      have : SmoothOfRelativeDimension (n - 1) YD.hom :=
        AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
      have : T2Space (ComplexPoint YD) := hT2D
      have : SecondCountableTopology (ComplexPoint YD) := hSCD
      (integralToRationalCohomology TD 2)
        (algebraicLineBundleFirstChernClass YD (n - 1) O1)
    let pPow : ∀ t : ℕ, Cohomology ℚ TD (2 * (t + 1)) :=
      fun t => Nat.rec
        (motive := fun t => Cohomology ℚ TD (2 * (t + 1)))
        p
        (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev p)
        t
    let nD : ℕ := 2 * (n - 1)
    let nB : ℕ := 2 * (n - 1 + 1)
    letI : T2Space (ComplexPoint YD) := hT2D
    letI : CompactSpace (ComplexPoint YD) := hCompactD
    letI : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD) := chartD
    letI : T2Space (ComplexPoint YB) := hT2B
    letI : CompactSpace (ComplexPoint YB) := hCompactB
    letI : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB) := chartB
    ∃ s : ℚ, s ≠ 0 ∧ ∀ deg : ℕ,
        let gysin (hdeg : 2 ≤ deg) (γ : Cohomology ℚ TD (deg - 2)) :
            (Cohomology ℚ TB deg : Type) :=
          Eq.mp (by
            have hm : (0 : ℤ) ≤ (deg - 2 : ℤ) := by
              have := hdeg
              omega
            have htarget :
                (0 : ℤ) ≤ (deg - 2 : ℤ) - (((nD : ℕ) : ℤ) - ((nB : ℕ) : ℤ)) := by
              dsimp [nD, nB]
              omega
            have hout :
                (((deg - 2 : ℤ) - (((nD : ℕ) : ℤ) - ((nB : ℕ) : ℤ))).toNat) = deg := by
              dsimp [nD, nB]
              omega
            simp only [dite_eq_left htarget, hout, TB])
            (complexOrientedGysinPushforward ℚ nD nB (ComplexPoint YD) (ComplexPoint YB)
              oD oB jTop (deg - 2 : ℤ)
              (Eq.mp (by
                have hm : (0 : ℤ) ≤ (deg - 2 : ℤ) := by
                  have := hdeg
                  omega
                have hin : ((deg - 2 : ℤ).toNat) = deg - 2 := by omega
                simp only [dite_eq_left hm, hin, TD]) γ))
        let term (l : Fin (r - 1))
            (βs : Π l : Fin (r - 1),
              if _h : 2 * l.val + 2 ≤ deg then
                (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
              else
                PUnit) : Cohomology ℚ TB deg :=
          if h : 2 * l.val + 2 ≤ deg then
            let d := deg - 2 * l.val - 2
            let β : Cohomology ℚ TZ d := Eq.mp (dite_eq_left h) (βs l)
            let βD : Cohomology ℚ TD d := cohomologyMap ℚ d πTop β
            let classOnD : Cohomology ℚ TD (deg - 2) :=
              if hl : l.val = 0 then
                Eq.mp (by
                  have hd : d = deg - 2 := by dsimp [d]; omega
                  rw [hd]) βD
              else
                let pow : Cohomology ℚ TD (2 * l.val) :=
                  Eq.mp (by
                    have hl0 : 1 ≤ l.val := by omega
                    have : 2 * ((l.val - 1) + 1) = 2 * l.val := by omega
                    exact congrArg (fun j => (Cohomology ℚ TD j : Type)) this) (pPow (l.val - 1))
                Eq.mp (by
                  have hcup : 2 * l.val + d = deg - 2 := by dsimp [d]; omega
                  exact congrArg (fun j => (Cohomology ℚ TD j : Type)) hcup)
                  (rationalCohomologyCupOnHC TD (2 * l.val) d pow βD)
            gysin (by omega) classOnD
          else
            0
        let qterm (l : Fin (r - 1))
            (βs : Π l : Fin (r - 1),
              if _h : 2 * l.val + 2 ≤ deg then
                (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
              else
                PUnit) : Cohomology ℚ TD deg :=
          if h : 2 * l.val + 2 ≤ deg then
            let d := deg - 2 * l.val - 2
            let β : Cohomology ℚ TZ d := Eq.mp (dite_eq_left h) (βs l)
            let βD : Cohomology ℚ TD d := cohomologyMap ℚ d πTop β
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
              (by dsimp [d]; omega : 2 * (l.val + 1) + d = deg))
              (rationalCohomologyCupOnHC TD (2 * (l.val + 1)) d (pPow l.val) βD)
          else
            0
        ∀ (l : Fin (r - 1)) (βs : Π l : Fin (r - 1),
              if _h : 2 * l.val + 2 ≤ deg then
                (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
              else
                PUnit),
          cohomologyMap ℚ deg jTop (term l βs) = s • qterm l βs := by
  intro _hr _hcodim YX YZ YD YB φOver ιOver jOver πSch πOver TX TZ TD TB
    φTop jTop πTop E hInv hCart OmD OD jSch Om1 O1 p pPow nD nB
  let : T2Space (ComplexPoint YD) := hT2D
  let : CompactSpace (ComplexPoint YD) := hCompactD
  let : T2Space (ComplexPoint YB) := hT2B
  let : CompactSpace (ComplexPoint YB) := hCompactB
  have hconn := smoothBlowup_connectedComplexPoints fX n r I hr hrn hcodim
  let : ConnectedSpace (ComplexPoint YD) := hconn.1
  let : ConnectedSpace (ComplexPoint YB) := hconn.2
  obtain ⟨chartD₀, chartB₀, oD₀, oB₀, hcanonical⟩ :=
    blowup_selfIntersection_complex_normalization fX n r I hr hrn hcodim
      hT2D hSCD hCompactD hT2B hCompactB
  obtain ⟨u, hu, hcompare⟩ := rationalGysin_orientation_comparison nD nB
    (ComplexPoint YD) (ComplexPoint YB) jTop chartD chartD₀ chartB chartB₀
    oD oD₀ oB oB₀
  refine ⟨-u, neg_ne_zero.mpr hu, ?_⟩
  intro deg gysin term qterm l βs
  by_cases h : 2 * l.val + 2 ≤ deg
  · have hd : 2 ≤ deg := by omega
    have hm : (0 : ℤ) ≤ (deg : ℤ) - 2 := by omega
    have ht : 0 ≤ (deg : ℤ) - 2 - ((nD : ℤ) - (nB : ℤ)) := by
      dsimp [nD, nB]
      omega
    have hmin : ((deg : ℤ) - 2).toNat = deg - 2 := by omega
    have htout : ((deg : ℤ) - 2 - ((nD : ℤ) - (nB : ℤ))).toNat = deg := by
      dsimp [nD, nB]
      omega
    have hin :
        (if _ : 0 ≤ (deg : ℤ) - 2 then Cohomology ℚ TD ((deg : ℤ) - 2).toNat
          else ModuleCat.of ℚ PUnit) = Cohomology ℚ TD (deg - 2) := by
      simp only [dite_eq_left hm, hmin]
    have hout :
        (if _ : 0 ≤ (deg : ℤ) - 2 - ((nD : ℤ) - (nB : ℤ)) then
          Cohomology ℚ TB ((deg : ℤ) - 2 - ((nD : ℤ) - (nB : ℤ))).toNat
          else ModuleCat.of ℚ PUnit) = Cohomology ℚ TB deg := by
      simp only [dite_eq_left ht, htout]
    let prep (γ : Cohomology ℚ TD (deg - 2)) :=
      cast (congrArg (fun M : ModuleCat ℚ => (M : Type)) hin.symm) γ
    let project := cast (congrArg (fun M : ModuleCat ℚ => (M : Type)) hout)
    let gysin₀ (γ : Cohomology ℚ TD (deg - 2)) : Cohomology ℚ TB deg :=
      project (@complexOrientedGysinPushforward ℚ _ nD nB (ComplexPoint YD)
        (ComplexPoint YB) _ _ chartD₀ _ _ _ chartB₀ _ oD₀ oB₀ jTop ((deg : ℤ) - 2) (prep γ))
    have project_smul {M N : ModuleCat ℚ} (e : M = N) (x : M) :
        cast (congrArg (fun A : ModuleCat ℚ => (A : Type)) e) (u • x) =
          u • cast (congrArg (fun A : ModuleCat ℚ => (A : Type)) e) x := by
      subst N
      rfl
    have hgysin (hdeg : 2 ≤ deg) (γ : Cohomology ℚ TD (deg - 2)) :
        gysin hdeg γ = u • gysin₀ γ := by
      change project (@complexOrientedGysinPushforward ℚ _ nD nB (ComplexPoint YD)
        (ComplexPoint YB) _ _ chartD _ _ _ chartB _ oD oB jTop ((deg : ℤ) - 2) (prep γ)) = _
      rw [hcompare ((deg : ℤ) - 2)]
      exact project_smul hout _
    have hl : l.val ≤ r - 2 := by have := l.isLt; omega
    let β : Cohomology ℚ TZ (deg - 2 * l.val - 2) := Eq.mp (dite_eq_left h) (βs l)
    have hc := hcanonical deg l.val hl h β
    simp only [term, qterm, dite_eq_left h]
    rw [hgysin hd, map_smul]
    let pBetti : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      HodgeAtoms.rationalCohomologyTauCetiEquiv TD 2 p
    have hPow : ∀ t, pPow t = (HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (t + 1))).symm
        ((singularCohomologyCupPower TD pBetti).val (t + 1)) := by
      intro t
      induction t with
      | zero =>
        symm
        show (HodgeAtoms.rationalCohomologyTauCetiEquiv TD 2).symm
            ((singularCohomologyCupPower TD pBetti).val 1) = p
        rw [HodgeAtoms.tangentClass_power_one TD pBetti]
        exact (HodgeAtoms.rationalCohomologyTauCetiEquiv TD 2).symm_apply_apply p
      | succ s ih =>
        apply (HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (s + 1 + 1))).injective
        show HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (s + 1) + 2)
            (rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 (pPow s) p) =
          HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (s + 1 + 1))
            ((HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (s + 1 + 1))).symm
              ((singularCohomologyCupPower TD pBetti).val (s + 1 + 1)))
        rw [LinearEquiv.apply_symm_apply, singularCohomologyCupPower_succ TD pBetti (s + 1),
          HodgeAtoms.rationalCohomologyTauCetiEquiv_cup, ih]
        change TD.singularCup ℚ _ _ (2 * (s + 1)) 2 (2 * (s + 1) + 2) rfl
            ((HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (s + 1)))
              ((HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (s + 1))).symm
                ((singularCohomologyCupPower TD pBetti).val (s + 1)))) pBetti =
          TD.singularCup ℚ _ _ (2 * (s + 1)) 2 (2 * (s + 1 + 1)) _
            ((singularCohomologyCupPower TD pBetti).val (s + 1)) pBetti
        rw [LinearEquiv.apply_symm_apply]
        rfl
    have hPowL := hPow l.val
    have hPowL1 := hPow (l.val - 1)
    rw [hPowL, hPowL1]
    letI : SmoothOfRelativeDimension (n - 1) YD.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
    letI : SecondCountableTopology (ComplexPoint YD) := hSCD
    have hp : p = (integralToRationalCohomology TD 2)
        (HodgeAtoms.exceptionalHyperplaneIntegralClass fX n r I hrn hT2D hSCD) := by
      show (integralToRationalCohomology TD 2)
          (algebraicLineBundleFirstChernClass YD (n - 1) O1) = _
      congr 1
      simp only [HodgeAtoms.exceptionalHyperplaneIntegralClass,
        HodgeAtoms.cartierDivisorRestrictedBundle_def]
      rfl
    have hpBetti : pBetti = HodgeAtoms.rationalCohomologyTauCetiEquiv TD 2
        ((integralToRationalCohomology TD 2)
          (HodgeAtoms.exceptionalHyperplaneIntegralClass fX n r I hrn hT2D hSCD)) := by
      show HodgeAtoms.rationalCohomologyTauCetiEquiv TD 2 p = _
      rw [hp]
    rw [hpBetti]
    have hπ : πOver = HodgeAtoms.masterExceptionalProj (Over.mk fX) I := rfl
    have hπTop : πTop = TopCat.ofHom (Point.continuousMap
        (HodgeAtoms.masterExceptionalProj (Over.mk fX) I)) := rfl
    rw [hπTop]
    exact (congrArg (u • ·) hc).trans (by rw [smul_neg, neg_smul])
  · simp [term, qterm, h]

end HodgeAtoms
