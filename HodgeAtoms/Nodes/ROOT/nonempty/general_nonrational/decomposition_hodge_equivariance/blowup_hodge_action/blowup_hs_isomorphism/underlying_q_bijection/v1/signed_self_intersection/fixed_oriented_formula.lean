module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import Hironaka.Scheme.Smooth.BlowUpSmooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.signed_self_intersection.hmul_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.signed_self_intersection.cohomology_map_degree_transport
import HodgeAtoms.Nodes.«def».projective_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open scoped BigOperators Manifold ContDiff

namespace HodgeAtoms

/-- With complex-normalized charts and orientations fixed on the exceptional divisor and the blow-up, the exceptional self-intersection formula holds in every natural degree for the recursively formed positive cup powers. -/
@[blueprint "signed_self_intersection_fixed_oriented_formula"]
theorem blowup_selfIntersection_fixed_oriented_formula
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n m r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n) (hm : m = n)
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
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let jOver : YD ⟶ YB :=
      Over.homMk I.exceptionalDivisor.subschemeι (by dsimp [YB, YD])
    letI : IsProjective YX.hom := by
      change IsProjective fX
      infer_instance
    letI : IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
    letI : SmoothOfRelativeDimension n YB.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
    letI : SmoothOfRelativeDimension (n - 1) YD.hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
    letI : SmoothOfRelativeDimension m YB.hom := by
      rw [hm]
      exact AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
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
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let TB := TopCat.of (ComplexPoint YB)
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
    let nB : ℕ := 2 * m
    letI : T2Space (ComplexPoint YD) := hT2D
    letI : CompactSpace (ComplexPoint YD) := hCompactD
    letI : T2Space (ComplexPoint YB) := hT2B
    letI : CompactSpace (ComplexPoint YB) := hCompactB
    ∀ (chartD : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD))
      (chartB : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB))
      (oD : @TauCeti.HomologicalOrientation (ComplexPoint YD) _ _ _ _ _ _ chartD nD)
      (oB : @TauCeti.HomologicalOrientation (ComplexPoint YB) _ _ _ _ _ _ chartB nB)
    (hoD : letI := chartD
      ∀ (y : ComplexPoint YD)
        (φ : OpenPartialHomeomorph (ComplexPoint YD) (Fin (n - 1) → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (n - 1) → ℂ) ω (ComplexPoint YD) →
        ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) nD).hom
            ((TauCeti.uliftIntHomologyIso TD nD).hom
              (oD.fundamentalClass (Module.finrank_fin_fun ℝ))) =
            chartLocalClass (n - 1) φ y hy)
    (hoB : letI := chartB
      ∀ (y : ComplexPoint YB)
        (φ : OpenPartialHomeomorph (ComplexPoint YB) (Fin m → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint YB) →
        ∀ hy : y ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair y) nB).hom
            ((TauCeti.uliftIntHomologyIso TB nB).hom
              (oB.fundamentalClass (Module.finrank_fin_fun ℝ))) =
            chartLocalClass m φ y hy)
    ,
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
  obtain rfl : m = n := hm
  intro YZ YD YB YX jOver πSch πOver TZ TD TB jTop πTop E
    hInv hCart OmD OD jSch Om1 O1 p pPow nD nB chartD chartB oD oB
    hoD hoB deg l hl hdeg β gysin d βD classOnD nextClass
  have cast_comp : ∀ {A B C : Type} (h₁ : A = B) (h₂ : B = C) (x : A),
      Eq.mp h₂ (Eq.mp h₁ x) = Eq.mp (h₁.trans h₂) x := by
    intro A B C h₁ h₂ x
    cases h₁
    cases h₂
    rfl
  have cast_eq : ∀ {A B : Type} (h₁ h₂ : A = B) (x : A), Eq.mp h₁ x = Eq.mp h₂ x :=
    fun h₁ h₂ x => rfl
  have eqToHom_comp : ∀ {M N P : ModuleCat ℚ} (h₁ : M = N) (h₂ : N = P) (x : (M : Type)),
      (eqToHom h₂).hom ((eqToHom h₁).hom x) = (eqToHom (h₁.trans h₂)).hom x := by
    intro M N P h₁ h₂ x
    cases h₁
    cases h₂
    rfl
  have eqToHom_self : ∀ {M : ModuleCat ℚ} (h : M = M) (x : (M : Type)),
      (eqToHom h).hom x = x := by
    intro M h x
    cases h
    rfl
  have eqToHom_eq_mp : ∀ {M N : ModuleCat ℚ} (h : M = N) (x : (M : Type)),
      (eqToHom h).hom x = Eq.mp (congrArg (fun M : ModuleCat ℚ => (M : Type)) h) x := by
    intro M N h x
    cases h
    rfl
  have hd_def : d = deg - 2 * l - 2 := rfl
  have hnD : nD = 2 * (m - 1) := rfl
  have hnB : nB = 2 * m := rfl
  have hnD2 : ((nD : ℕ) : ℤ) = 2 * ((m : ℤ) - 1) := by omega
  have hnB2 : ((nB : ℕ) : ℤ) = 2 * (m : ℤ) := by omega
  have hm0 : (0 : ℤ) ≤ (↑deg : ℤ) - 2 * (↑l : ℤ) - 2 := by omega
  have hd0 : ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2).toNat = d := by omega
  have hdeg2 : ((↑deg : ℤ) - 2).toNat = deg - 2 := by omega
  have hdeg_nonneg : (0 : ℤ) ≤ (↑deg : ℤ) := by omega
  have hdeg_2_nonneg : (0 : ℤ) ≤ (↑deg : ℤ) - 2 := by omega
  have h2m_l : (0 : ℤ) ≤ 2 * (↑l : ℤ) + ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) := by omega
  have h2m_succ : (0 : ℤ) ≤ 2 * ((l + 1 : ℕ) : ℤ) + ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) := by omega
  have h2l2 : (2 * (↑l : ℤ) + ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2)).toNat = 2 * l + d := by omega
  have h2l1 : (2 * (((l + 1 : ℕ)) : ℤ) + ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2)).toNat
      = 2 * (l + 1) + d := by omega
  let HqC : TopCat.{0} → ℤ → ModuleCat ℚ :=
    fun T m => if _h : 0 ≤ m then Cohomology ℚ T m.toNat else ModuleCat.of ℚ PUnit
  let pullC {T₁ T₂ : TopCat.{0}} (f : T₁ ⟶ T₂) (m : ℤ) :
      (HqC T₂ m : Type) →ₗ[ℚ] (HqC T₁ m : Type) :=
    if hm : 0 ≤ m then
      (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm).symm).hom.comp
        ((cohomologyMap ℚ m.toNat f).comp
          (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm)).hom)
    else 0
  letI : SmoothOfRelativeDimension (m - 1) YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX m r I hrn
  let pC : Cohomology ℚ TD 2 :=
    (integralToRationalCohomology TD 2)
      (algebraicLineBundleFirstChernClass YD (m - 1) (cartierDivisorRestrictedBundle E hCart))
  let mulC (t : ℕ) (m : ℤ) (x : (HqC TD m : Type)) : (HqC TD (2 * (t : ℤ) + m) : Type) :=
    if hm : 0 ≤ m then
      let xm : Cohomology ℚ TD m.toNat :=
        (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm)).hom x
      let h2m : 0 ≤ 2 * (t : ℤ) + m := by omega
      let res : Cohomology ℚ TD (2 * (t : ℤ) + m).toNat :=
        if ht : t = 0 then
          Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (by omega)) xm
        else
          let pow : Cohomology ℚ TD (2 * t) :=
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (by omega))
              (localTrivRationalCohomologyPowers TD pC (t - 1))
          Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (by omega))
            (rationalCohomologyCupOnHC TD (2 * t) m.toNat pow xm)
      (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left h2m).symm).hom res
    else 0
  let πSchC : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
    I.exceptionalDivisor.subschemeMap I I.blowUpπ (I.le_map_comap I.blowUpπ)
  let πTopC : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap (Over.homMk πSchC (by
    show πSchC ≫ (I.subschemeι ≫ fX) = I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX
    rw [← Category.assoc]
    exact I.exceptionalDivisor.subschemeMap_subschemeι_assoc I I.blowUpπ
      (I.le_map_comap I.blowUpπ) fX)))
  let γc : (HqC TZ ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) : Type) :=
    (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm0).symm).hom
      (Eq.mp (congrArg (fun j => (Cohomology ℚ TZ j : Type)) hd0.symm) β)
  let πγ : (HqC TD ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) : Type) :=
    pullC πTopC ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) γc
  let lhsIn : (HqC TD ((↑deg : ℤ) - 2) : Type) :=
    (@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (HqC TD)
      (show 2 * (↑l : ℤ) + ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) = (↑deg : ℤ) - 2 by ring))).hom
      (mulC l ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) πγ)
  let gysinOut : (HqC TB (↑deg : ℤ) : Type) :=
    (@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (HqC TB)
      (show ((↑deg : ℤ) - 2) - (((nD : ℕ) : ℤ) - ((nB : ℕ) : ℤ)) = (↑deg : ℤ) by omega))).hom
      (complexOrientedGysinPushforward ℚ nD nB (ComplexPoint YD) (ComplexPoint YB)
        oD oB jTop ((↑deg : ℤ) - 2) lhsIn)
  let rhsC : (HqC TD (↑deg : ℤ) : Type) :=
    -((@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (HqC TD)
      (show 2 * (((l + 1 : ℕ)) : ℤ) + ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) = (↑deg : ℤ) by
        push_cast; ring))).hom
      (mulC (l + 1) ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) πγ))
  have hpC : pC = p := by
    show (integralToRationalCohomology TD 2)
      (algebraicLineBundleFirstChernClass YD (m - 1) (cartierDivisorRestrictedBundle E hCart)) = p
    rw [cartierDivisorRestrictedBundle_def E hCart]
  have hpowC : ∀ t : ℕ, localTrivRationalCohomologyPowers TD pC t = pPow t := by
    intro t
    rw [hpC]
    exact localTrivRationalCohomologyPowers_apply TD p t
  have hβD : βD = cohomologyMap ℚ d πTop β := rfl
  have hclassOnD : classOnD = if hl0 : l = 0 then
        Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (show d = deg - 2 by omega)) βD
      else Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
          (show 2 * l + d = deg - 2 by omega))
        (rationalCohomologyCupOnHC TD (2 * l) d
          (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
            (show 2 * ((l - 1) + 1) = 2 * l by omega)) (pPow (l - 1))) βD) := rfl
  have hnextClass : nextClass =
      Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (show 2 * (l + 1) + d = deg by omega))
      (rationalCohomologyCupOnHC TD (2 * (l + 1)) d (pPow l) βD) := rfl
  have hin_c : (Cohomology ℚ TD (deg - 2) : Type) =
      ((if _h : (0 : ℤ) ≤ (↑deg : ℤ) - 2 then Cohomology ℚ TD ((↑deg : ℤ) - 2).toNat
        else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type) := by
    simp only [dite_eq_left hdeg_2_nonneg, hdeg2]
  have hout_c : ((if _h : (0 : ℤ) ≤ ((↑deg : ℤ) - 2) - (((nD : ℕ) : ℤ) - ((nB : ℕ) : ℤ))
        then Cohomology ℚ TB (((↑deg : ℤ) - 2) - (((nD : ℕ) : ℤ) - ((nB : ℕ) : ℤ))).toNat
        else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type) = (Cohomology ℚ TB deg : Type) := by
    have ht : (0 : ℤ) ≤ ((↑deg : ℤ) - 2) - (((nD : ℕ) : ℤ) - ((nB : ℕ) : ℤ)) := by omega
    have hout : (((↑deg : ℤ) - 2) - (((nD : ℕ) : ℤ) - ((nB : ℕ) : ℤ))).toNat = deg := by omega
    simp only [dite_eq_left ht, hout]
  have hgysin_apply : ∀ (h : 2 ≤ deg) (γ : Cohomology ℚ TD (deg - 2)),
      gysin h γ = Eq.mp hout_c (complexOrientedGysinPushforward ℚ nD nB (ComplexPoint YD)
        (ComplexPoint YB) oD oB jTop ((↑deg : ℤ) - 2) (Eq.mp hin_c γ)) :=
    fun h γ => rfl
  have hXproj : «def.projective_variety» X fX := ⟨inferInstance, inferInstance⟩
  have hπSchC : πSchC = πSch :=
    (Scheme.IdealSheafData.comapIso_hom_snd I I.blowUpπ).symm
  have hπTopC : πTopC = πTop := by
    show TopCat.ofHom (Point.continuousMap (Over.homMk πSchC _ : YD ⟶ YZ)) =
      TopCat.ofHom (Point.continuousMap (Over.homMk πSch _ : YD ⟶ YZ))
    simp only [hπSchC]
  have hC : pullC jTop (↑deg : ℤ) gysinOut = rhsC :=
    exceptional_gysin_self_intersection fX m r hXproj I hr hrn chartD oD hoD chartB oB hoB
      (↑deg : ℤ) l hl γc
  have hmul_l0 := signedSelfIntersectionMulTransport (localTrivRationalCohomologyPowers TD pC)
    pPow hpowC deg l hdeg l πγ
  have hmul_succ0 := signedSelfIntersectionMulTransport (localTrivRationalCohomologyPowers TD pC)
    pPow hpowC deg l hdeg (l + 1) πγ
  have hτmul_l : Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) h2l2)
      ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left h2m_l)).hom
        (mulC l ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) πγ)) = _ := hmul_l0
  have hτmul_succ : Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) h2l1)
      ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left h2m_succ)).hom
        (mulC (l + 1) ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) πγ)) = _ := hmul_succ0
  have hπγ_def : πγ = pullC πTopC ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) γc := rfl
  have hpullC_def : ∀ {T₁ T₂ : TopCat.{0}} (f : T₁ ⟶ T₂) (mm : ℤ),
      pullC f mm = if hm : 0 ≤ mm then
        (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm).symm).hom.comp
          ((cohomologyMap ℚ mm.toNat f).comp
            (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm)).hom)
      else 0 := by
    intro T₁ T₂ f mm
    rfl
  have hγc_def : γc = (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm0).symm).hom
      (Eq.mp (congrArg (fun j => (Cohomology ℚ TZ j : Type)) hd0.symm) β) := rfl
  have hlhsIn_def : lhsIn = (@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (HqC TD)
      (show 2 * (↑l : ℤ) + ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) = (↑deg : ℤ) - 2 by ring))).hom
      (mulC l ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) πγ) := rfl
  have hgysinOut_def : gysinOut = (@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (HqC TB)
      (show ((↑deg : ℤ) - 2) - (((nD : ℕ) : ℤ) - ((nB : ℕ) : ℤ)) = (↑deg : ℤ) by omega))).hom
      (complexOrientedGysinPushforward ℚ nD nB (ComplexPoint YD) (ComplexPoint YB)
        oD oB jTop ((↑deg : ℤ) - 2) lhsIn) := rfl
  have hrhsC_def : rhsC = -((@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (HqC TD)
      (show 2 * (((l + 1 : ℕ)) : ℤ) + ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) = (↑deg : ℤ) by
        push_cast; ring))).hom
      (mulC (l + 1) ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) πγ)) := rfl
  have hE1 : Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) hd0)
      ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm0)).hom πγ) = βD := by
    rw [hβD, hπγ_def, hpullC_def]
    simp only [dite_eq_left hm0, LinearMap.comp_apply]
    rw [eqToHom_comp, eqToHom_self, hγc_def, eqToHom_comp, eqToHom_self,
      singularCohomologyMap_degree_transport πTopC hd0, cast_comp, hπTopC]
    congr 1
  have hcup' : 2 * l + d = deg - 2 := by omega
  have hnext' : 2 * (l + 1) + d = deg := by omega
  have hInput : Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) hdeg2)
      ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hdeg_2_nonneg)).hom lhsIn) = classOnD := by
    calc Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) hdeg2)
          ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hdeg_2_nonneg)).hom lhsIn)
        = Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) hcup')
            (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) h2l2)
              ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left h2m_l)).hom
                (mulC l ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) πγ))) := by
          rw [hlhsIn_def, eqToHom_comp, eqToHom_eq_mp, eqToHom_eq_mp]
          simp only [cast_comp]
      _ = classOnD := by
          rw [hτmul_l]
          by_cases hl0 : l = 0
          · subst hl0
            rw [hclassOnD, dite_eq_left rfl, dite_eq_left rfl]
            show Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) hcup')
                (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
                    (show d = 2 * 0 + d by omega))
                  (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) hd0)
                    ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm0)).hom πγ))) =
              Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
                (show d = deg - 2 by omega)) βD
            rw [hE1]
            simp only [cast_comp]
          · rw [hclassOnD, dite_eq_right hl0, dite_eq_right hl0]
            show Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) hcup')
                (rationalCohomologyCupOnHC TD (2 * l) d
                  (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
                    (show 2 * ((l - 1) + 1) = 2 * l by omega)) (pPow (l - 1)))
                  (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) hd0)
                    ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm0)).hom πγ))) =
              Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
                  (show 2 * l + d = deg - 2 by omega))
                (rationalCohomologyCupOnHC TD (2 * l) d
                  (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
                    (show 2 * ((l - 1) + 1) = 2 * l by omega)) (pPow (l - 1))) βD)
            rw [hE1]
  have hInput'' : lhsIn = Eq.mp hin_c classOnD := by
    have key : Eq.mp hin_c.symm lhsIn = classOnD := by
      rw [← hInput, eqToHom_eq_mp, cast_comp]
    have h2 := congrArg (Eq.mp hin_c) key
    rw [cast_comp] at h2
    exact (cast_eq (hin_c.symm.trans hin_c) (Eq.refl _) lhsIn).symm.trans h2
  have hOutput : (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hdeg_nonneg)).hom rhsC
      = -nextClass := by
    calc (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hdeg_nonneg)).hom rhsC
        = -Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) hnext')
            (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) h2l1)
              ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left h2m_succ)).hom
                (mulC (l + 1) ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2) πγ))) := by
          rw [hrhsC_def, map_neg, eqToHom_comp, eqToHom_eq_mp, eqToHom_eq_mp]
          simp only [cast_comp]
      _ = -nextClass := by
          rw [hτmul_succ, dite_eq_right (show ¬ ((l + 1 : ℕ) = 0) by omega), hnextClass]
          show -Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) hnext')
              (rationalCohomologyCupOnHC TD (2 * (l + 1)) d
                (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
                  (show 2 * (((l + 1) - 1) + 1) = 2 * (l + 1) by omega)) (pPow ((l + 1) - 1)))
                (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) hd0)
                  ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm0)).hom πγ))) =
            -Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
                (show 2 * (l + 1) + d = deg by omega))
              (rationalCohomologyCupOnHC TD (2 * (l + 1)) d (pPow l) βD)
          rw [hE1]
          congr 1
  have hGysin : ∀ h : 2 ≤ deg,
      (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hdeg_nonneg)).hom gysinOut
        = gysin h classOnD := by
    intro h
    rw [hgysin_apply h classOnD, ← hInput'', hgysinOut_def, eqToHom_comp, eqToHom_eq_mp]
  have hOuter : (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hdeg_nonneg)).hom
        (pullC jTop (↑deg : ℤ) gysinOut) =
      cohomologyMap ℚ deg jTop
        ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hdeg_nonneg)).hom gysinOut) := by
    rw [hpullC_def]
    simp only [dite_eq_left hdeg_nonneg, LinearMap.comp_apply]
    rw [eqToHom_comp, eqToHom_self]
    rfl
  calc cohomologyMap ℚ deg jTop (gysin (by omega) classOnD)
      = cohomologyMap ℚ deg jTop
          ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hdeg_nonneg)).hom gysinOut) := by
        rw [hGysin (by omega)]
    _ = (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hdeg_nonneg)).hom
          (pullC jTop (↑deg : ℤ) gysinOut) := by
        rw [hOuter]
    _ = (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hdeg_nonneg)).hom rhsC := by
        rw [hC]
    _ = -nextClass := hOutput

end HodgeAtoms
