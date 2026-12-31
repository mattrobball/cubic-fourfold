module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.exceptional_hyperplane_integral_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import Mathlib.Algebra.GroupWithZero.Action.Regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.signed_self_intersection.fixed_oriented_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.tangent_class.power_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle.api
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Int.Range
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.GroupTheory.Finiteness
import TauCeti.RingTheory.GradedAlgebra.FiniteType
import TauCeti.Topology.Algebra.ConstMulAction


public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open scoped BigOperators

namespace HodgeAtoms

/-- A choice of complex-normalized orientations gives the exceptional self-intersection
formula in natural degrees for recursively formed positive cup powers. -/
@[blueprint "signed_self_intersection_complex_normalization"]
theorem blowup_selfIntersection_complex_normalization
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
    (hT2B : T2Space (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (hCompactB : CompactSpace (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    :
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    let jOver : YD ⟶ YB :=
      Over.homMk I.exceptionalDivisor.subschemeι (by dsimp [YB, YD])
    let πOver : YD ⟶ YZ := HodgeAtoms.masterExceptionalProj (Over.mk fX) I
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let TB := TopCat.of (ComplexPoint YB)
    let jTop : TD ⟶ TB := TopCat.ofHom (Point.continuousMap jOver)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let p : Cohomology ℚ TD 2 :=
      (integralToRationalCohomology TD 2)
        (HodgeAtoms.exceptionalHyperplaneIntegralClass fX n r I hrn hT2D hSCD)
    let pBetti : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      HodgeAtoms.rationalCohomologyTauCetiEquiv TD 2 p
    let pPow : ∀ t : ℕ, Cohomology ℚ TD (2 * (t + 1)) :=
      fun t => (HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (t + 1))).symm
        ((singularCohomologyCupPower TD pBetti).val (t + 1))
    let nD : ℕ := 2 * (n - 1)
    let nB : ℕ := 2 * (n - 1 + 1)
    letI : T2Space (ComplexPoint YD) := hT2D
    letI : CompactSpace (ComplexPoint YD) := hCompactD
    letI : T2Space (ComplexPoint YB) := hT2B
    letI : CompactSpace (ComplexPoint YB) := hCompactB
    ∃ (chartD : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD))
      (chartB : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB))
      (oD : @TauCeti.HomologicalOrientation (ComplexPoint YD) _ _ _ _ _ _ chartD nD)
      (oB : @TauCeti.HomologicalOrientation (ComplexPoint YB) _ _ _ _ _ _ chartB nB),
      letI : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD) := chartD
      letI : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB) := chartB
      ∀ (deg l : ℕ) (_hl : l ≤ r - 2) (_h : 2 * l + 2 ≤ deg)
        (β : Cohomology ℚ TZ (deg - 2 * l - 2)),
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
        let d := deg - 2 * l - 2
        let βD : Cohomology ℚ TD d := cohomologyMap ℚ d πTop β
        let classOnD : Cohomology ℚ TD (deg - 2) :=
          if hl : l = 0 then
            Eq.mp (by
              have hd : d = deg - 2 := by dsimp [d]; omega
              rw [hd]) βD
          else
            let pow : Cohomology ℚ TD (2 * l) :=
              Eq.mp (by
                have hl0 : 1 ≤ l := by omega
                have : 2 * ((l - 1) + 1) = 2 * l := by omega
                exact congrArg (fun j => (Cohomology ℚ TD j : Type)) this) (pPow (l - 1))
            Eq.mp (by
              have hcup : 2 * l + d = deg - 2 := by dsimp [d]; omega
              exact congrArg (fun j => (Cohomology ℚ TD j : Type)) hcup)
              (rationalCohomologyCupOnHC TD (2 * l) d pow βD)
        let nextClass : Cohomology ℚ TD deg :=
          Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
            (by dsimp [d]; omega : 2 * (l + 1) + d = deg))
            (rationalCohomologyCupOnHC TD (2 * (l + 1)) d (pPow l) βD)
        cohomologyMap ℚ deg jTop (gysin (by omega) classOnD) = -nextClass := by
  classical
  intro YZ YD YB jOver πOver TZ TD TB jTop πTop p pBetti pPow nD nB
  letI : T2Space (ComplexPoint YD) := hT2D
  letI : SecondCountableTopology (ComplexPoint YD) := hSCD
  letI : CompactSpace (ComplexPoint YD) := hCompactD
  letI : T2Space (ComplexPoint YB) := hT2B
  letI : CompactSpace (ComplexPoint YB) := hCompactB
  letI : SmoothOfRelativeDimension (n - 1) YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
  let m : ℕ := Nat.succ (n - 1)
  have hm : m = n := by dsimp [m]; omega
  have hmCenter : m - r = n - r := by dsimp [m]; omega
  letI : SmoothOfRelativeDimension m fX := by
    rw [hm]
    infer_instance
  letI : SmoothOfRelativeDimension (m - r) (I.subschemeι ≫ fX) := by
    rw [hmCenter]
    infer_instance
  have hmD : m - 1 = n - 1 := rfl
  letI : SmoothOfRelativeDimension (m - 1) YD.hom := by
    rw [hmD]
    exact AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
  letI : SmoothOfRelativeDimension m YB.hom := by
    rw [hm]
    exact AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
  obtain ⟨chartD, oD, hoD⟩ := complexChartTauOrientation (m - 1) (ComplexPoint YD)
  obtain ⟨chartB, oB, hoB⟩ := complexChartTauOrientation m (ComplexPoint YB)
  refine ⟨chartD, chartB, oD, oB, ?_⟩
  have hFormula := HodgeAtoms.blowup_selfIntersection_fixed_oriented_formula
    fX n m r I hr hrn hm hcodim hT2D hSCD hCompactD hT2B hCompactB
    chartD chartB oD oB hoD hoB
  have hPow : ∀ t, pPow t = Nat.rec (motive := fun t => Cohomology ℚ TD (2 * (t + 1))) p
        (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev p) t := by
    intro t
    induction t with
    | zero =>
      show (HodgeAtoms.rationalCohomologyTauCetiEquiv TD 2).symm
          ((singularCohomologyCupPower TD pBetti).val 1) = p
      rw [HodgeAtoms.tangentClass_power_one TD pBetti]
      exact (HodgeAtoms.rationalCohomologyTauCetiEquiv TD 2).symm_apply_apply p
    | succ s ih =>
      apply (HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (s + 1 + 1))).injective
      show HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (s + 1 + 1))
          ((HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (s + 1 + 1))).symm
            ((singularCohomologyCupPower TD pBetti).val (s + 1 + 1))) =
        HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (s + 1) + 2)
          (rationalCohomologyCupOnHC TD (2 * (s + 1)) 2
            (Nat.rec (motive := fun t => Cohomology ℚ TD (2 * (t + 1))) p
              (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev p) s) p)
      rw [LinearEquiv.apply_symm_apply, singularCohomologyCupPower_succ TD pBetti (s + 1),
        HodgeAtoms.rationalCohomologyTauCetiEquiv_cup, ← ih]
      change TD.singularCup ℚ _ _ (2 * (s + 1)) 2 (2 * (s + 1 + 1)) _
          ((singularCohomologyCupPower TD pBetti).val (s + 1)) pBetti =
        TD.singularCup ℚ _ _ (2 * (s + 1)) 2 (2 * (s + 1) + 2) rfl
          ((HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (s + 1)))
            ((HodgeAtoms.rationalCohomologyTauCetiEquiv TD (2 * (s + 1))).symm
              ((singularCohomologyCupPower TD pBetti).val (s + 1)))) pBetti
      rw [LinearEquiv.apply_symm_apply]
      rfl
  intro deg l hl h β
  have hc := hFormula deg l hl h β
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
  let pOld : Cohomology ℚ TD 2 :=
    have : SmoothOfRelativeDimension (n - 1) YD.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
    have : T2Space (ComplexPoint YD) := hT2D
    have : SecondCountableTopology (ComplexPoint YD) := hSCD
    (integralToRationalCohomology TD 2)
      (algebraicLineBundleFirstChernClass YD (n - 1) O1)
  let πSch : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
    (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
  let πOverOld : YD ⟶ YZ := Over.homMk πSch (by
    dsimp [YZ, YD]
    have hπ : πSch ≫ I.subschemeι =
        I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
      simp [πSch, Scheme.IdealSheafData.exceptionalDivisor]
    calc
      πSch ≫ (I.subschemeι ≫ fX) = (πSch ≫ I.subschemeι) ≫ fX := (Category.assoc _ _ _).symm
      _ = (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ) ≫ fX := by rw [hπ]
      _ = I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX := rfl)
  have hPowL := hPow l
  have hPowL1 := hPow (l - 1)
  rw [hPowL, hPowL1]
  have hπeq : πOver = πOverOld := rfl
  have hπTop : πTop =
      TopCat.ofHom (Point.continuousMap πOverOld) := rfl
  have hp : p = pOld := by
    show (integralToRationalCohomology TD 2)
        (HodgeAtoms.exceptionalHyperplaneIntegralClass fX n r I hrn hT2D hSCD) =
      (integralToRationalCohomology TD 2)
        (algebraicLineBundleFirstChernClass YD (n - 1) O1)
    congr 1
    simp only [HodgeAtoms.exceptionalHyperplaneIntegralClass,
      HodgeAtoms.cartierDivisorRestrictedBundle_def]
    rfl
  rw [hp, hπTop]
  exact hc

end HodgeAtoms
