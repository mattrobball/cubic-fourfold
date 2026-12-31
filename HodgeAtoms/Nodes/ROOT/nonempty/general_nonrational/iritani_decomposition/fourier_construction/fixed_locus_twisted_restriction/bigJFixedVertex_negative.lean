module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.negative_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixedEulerJTerm_finite_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_moments
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_zero_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_coordinates
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_tail.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_tail
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.gluing

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

/-- For a rational equivariant big J point and a torus fixed component with nonzero normal weights, take compatible stages of the restricted inverse-lambda expansion and a compatible positive input with zero initial stage equal to their nonnegative part after subtracting z. Each negative coefficient equals the corresponding output of the inverse Euler twisted J stage, with degrees pushed to the ambient variety and any homogeneous cohomology basis. -/
theorem bigJFixedVertex_negative :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (A : InvertibleSheaf Y.over.left), IsAmple Y.over.left A →
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
      ∀ {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ),
        (∀ n, {j | pos j ≤ n}.Finite) →
      ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
        (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart F) (deg j)) →
      ∀ fam : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
          LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ,
        IsEquivariantBigJPoint Y A degx pos fam →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        let ω := energyOnEffectiveNumericalClasses Y.over.hom A
        let H := CohomologyRing F
        ∀ (hi : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q)
          (e : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
            LaurentSeries (LaurentPolynomial H)),
          (∀ d m, CenterInverseLambdaExpansion (ComplexPoint F.over)
            (localizedBorelPullback (Point.continuousMap i) hi (fam d m)) (e d m)) →
          ∀ (f τ : ∀ n, EulerLoopStage ω degx pos H n),
            HasInverseLambdaStageCoefficients ω degx pos e f →
            (∀ n, eulerLoopTransition ω degx pos H n (τ (n+1)) = τ n) →
            (∀ n, τ n ∈ eulerLoopStagePositive ω degx pos H n) → τ 0 = 0 →
            (∀ (n : ℕ) (k : ℤ), eulerLoopCoeff ω degx pos H n k (τ n) =
              if 0 ≤ k then eulerLoopCoeff ω degx pos H n k
                (f n - (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] (1 : H))
              else 0) →
            ∀ (n : ℕ) (k : ℤ), k < 0 →
              eulerLoopCoeff ω degx pos H n k
                (eulerJStage (novikovDegree Y) ω degx pos
                  (numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i))
                  (eulerNormalizationTwistedCorrelator F hWt V) φ deg
                  (fun j => equivariantEulerClass F hWt V * (1 ⊗ₜ[ℂ] dualVectors F φ j))
                  (fun _ => 1) n (τ n)) =
              eulerLoopCoeff ω degx pos H n k (f n) := by
  classical
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  refine fun A ha F i _ hi {Wt} hw V hv {J} _ degx pos hp {ν} _ _ φ deg hd fam hj => ?_
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro ω H heq e he f τ hf ht hpτ hzero hcoeff n
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  obtain ⟨N, b, δ, bd, corr, a, hb, hbd, hc, hinfty, hjstage⟩ :=
    (bigJFixed_isEquivariantBigJPoint_iff Y A degx pos fam).mp hj
  let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
  let B := EulerStage ω degx pos n ⊗[ℂ] H
  let ambient (k : ℤ) : B :=
    ∑ᶠ (p : effectiveNumericalCurveClasses Y.over.hom × (J →₀ ℕ)) (l : ℤ),
      (eulerStageMonomial ω degx pos n p.1 p.2 *
        laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
        (Polynomial.toLaurent (E.symm
          (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) heq
            (a p.1 p.2 k)))).coeff l
  let shift (k : ℤ) := (LinearMap.mulRight ℂ
    (laurentToEulerStage ω degx pos n (LaurentPolynomial.T k))).rTensor H
  let z := (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] (1 : H)
  let emb := numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i)
  let dual := fun j => equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ j)
  let term (u : EulerLoopStage ω degx pos H n) := eulerJTerm (novikovDegree Y)
    ω degx pos emb (eulerNormalizationTwistedCorrelator F hw V) φ deg dual (fun _ => 1) n u
  let stable := JIndex (effectiveNumericalCurveClasses F.over.hom) ν
  obtain ⟨t, htcomp, hteven, ht0, hstage⟩ :=
    (bigJFixed_isBigJStageFamily_iff (novikovDegree Y) ω degx pos b δ bd 1 corr a).mp hjstage
  let pull := borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) heq
  let res : BorelCohomologyRing (ComplexPoint Y.over) ℂ →+ Polynomial H :=
    E.symm.toRingHom.toAddMonoidHom.comp pull.toRingHom.toAddMonoidHom
  have hres (p : Polynomial ℂ) (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ) :
      res (p • x) = p.map (algebraMap ℂ H) * res x := by
    change E.symm (pull (Polynomial.aeval (borelLambda (ComplexPoint Y.over) ℂ) p * x)) =
      _ * E.symm (pull x)
    rw [map_mul, map_mul]
    congr 1
    let triv : ∀ t : ℂˣ, ∀ q : ComplexPoint F.over, t • q = q := fun _ _ => rfl
    have hC (c : ℂ) : E.symm (algebraMap ℂ _ c) = Polynomial.C (algebraMap ℂ H c) :=
      E.symm_apply_eq.mpr (((borelTrivialActionPolynomialEquiv_spec _ triv).1 _).trans
        ((ordinaryToBorelCohomology _ triv).commutes c)).symm
    have hX : E.symm (pull (borelLambda (ComplexPoint Y.over) ℂ)) = Polynomial.X := by
      rw [show pull (borelLambda (ComplexPoint Y.over) ℂ) = borelLambda (ComplexPoint F.over) ℂ
        from borelCohomologyRingPullback_lambda _ heq]
      exact E.symm_apply_eq.mpr (borelTrivialActionPolynomialEquiv_spec _ triv).2.symm
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, Polynomial.map_add, hp, hq]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
        map_pow, Polynomial.aeval_X, map_mul, pull.commutes, map_pow, map_mul,
        hC, map_pow, hX, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]
  obtain ⟨restrict, hrestrict⟩ := bigJFixed_restrict_coordinates ω degx pos b n res hres
  let input (k : ℤ) := restrict (eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n k (t n))
  let output (k : ℤ) := ∑ j, restrict (stageBasisCoordinates ω degx pos b n
    (equivariantBigJStageCoefficient (novikovDegree Y) ω degx pos δ corr n (t n)
      (-k - 1).toNat j) (bd j))
  have hamb (k : ℤ) : ambient k =
      (if k = 1 then restrict (stageBasisCoordinates ω degx pos b n 1 1) else 0) +
        input k + if k < 0 then output k else 0 := by
    let v (p : effectiveNumericalCurveClasses Y.over.hom × (J →₀ ℕ)) :=
      stageBasisCoordinates ω degx pos b n (eulerStageMonomial ω degx pos n p.1 p.2)
        (a p.1 p.2 k)
    obtain ⟨P, hP, _⟩ := stageFamily_finsum_eq_sum (H := H) ω degx pos
      (fun m => (ampleEnergy_nonneg_and_finite Y.over.hom A ha).2 m) hp n
      (fun _ _ => 0) (by simp)
    have hvzero (p) (h : p ∉ P) : v p = 0 := by
      unfold v
      rw [hP p h, bigJFixed_stageBasisCoordinates_eq]
      exact Finset.sum_eq_zero fun j _ => by rw [zero_mul, TensorProduct.zero_tmul]
    trans ∑ᶠ p, restrict (v p)
    · exact finsum_congr fun p => (hrestrict _ _).symm
    trans restrict (∑ᶠ p, v p)
    · rw [finsum_eq_sum_of_support_subset (fun p => restrict (v p)) (s := P) (by
            intro p hp'
            by_contra h
            exact hp' ((congrArg restrict (hvzero p h)).trans (map_zero restrict))),
          finsum_eq_sum_of_support_subset v (s := P) (by
            intro p hp'
            by_contra h
            exact hp' (hvzero p h)), map_sum]
    unfold v
    rw [hstage]
    simp only [map_add, apply_ite restrict, map_zero, map_sum, input, output]
  have hneg (k : ℤ) (hk : k < 0) : ambient k = output k := by
    have htneg : eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n k (t n) = 0 := by
      change t n ∈ LinearMap.ker (eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n k)
      apply Submodule.span_le.mpr _ (hteven n)
      rintro _ ⟨d, m, l, j, v, _, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [eulerLoopCoeff_def, LinearMap.rTensor_tmul]
      change ((HahnSeries.single (j : ℤ) (eulerStageMonomial ω degx pos n d m *
        laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) :
        LaurentSeries (EulerStage ω degx pos n)).coeff k) ⊗ₜ[ℂ] v = 0
      rw [HahnSeries.coeff_single_of_ne (show k ≠ (j : ℤ) by omega), TensorProduct.zero_tmul]
    rw [hamb, ite_eq_right (show k ≠ 1 by omega), ite_eq_left hk]
    unfold input
    rw [htneg, map_zero, zero_add, zero_add]
  have hpos (k : ℤ) (hk : 0 ≤ k) :
      ambient k = eulerLoopCoeff ω degx pos H n k z + input k := by
    rw [hamb, ite_eq_right (not_lt.mpr hk), add_zero]
    congr 1
    unfold z
    rw [eulerLoopCoeff_def, LinearMap.rTensor_tmul]
    change _ = ((HahnSeries.single (1 : ℤ) (1 : EulerStage ω degx pos n) :
      LaurentSeries (EulerStage ω degx pos n)).coeff k) ⊗ₜ[ℂ] (1 : H)
    split
    · rename_i hk1
      rw [hk1, HahnSeries.coeff_single_same, hrestrict,
        show res 1 = 1 from (congrArg E.symm (map_one pull)).trans (map_one E.symm),
        map_one, finsum_eq_single _ (0 : ℤ)]
      · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, LaurentPolynomial.T_zero,
          map_one, one_mul]
      · intro l hl
        rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hl, TensorProduct.tmul_zero]
    · rename_i hk1
      rw [HahnSeries.coeff_single_of_ne hk1, TensorProduct.zero_tmul]
  obtain ⟨C, r, moving, hC, hthree, hm, hmoving, houtput⟩ :=
    bigJFixed_localization Y A ha F i hi degx pos hp heq b δ bd hb hbd corr hc
      t htcomp hteven ht0 n restrict hrestrict
  let R := Localization (equivariantChowDenominators.{0} 1)
  let total (k : ℤ) : B := ∑ j, moving j k
  have hrec := bigJFixed_jump_sum Finset.univ (fun j k => shift k (moving j k)) (by
    intro j _
    obtain ⟨X, line, χ, hχ, w, cycle, push, hrank, hnil, heval⟩ := hm j
    obtain ⟨ψ, hψ, hunit⟩ := bigJFixed_normalized_cap X line hrank χ hχ hnil
    let C := Module.End R (LocalizedEquivariantChow X)
    let tχ : Rˣ := (isUnit_algebraMap_characterGenerator hχ).unit
    let u := Units.map (algebraMap R C).toMonoidHom tχ⁻¹ * ψ
    have hu : IsNilpotent (1 - (u : C)) := by
      change IsNilpotent (1 - algebraMap R C (↑tχ⁻¹ : R) * (ψ : C))
      rw [← Algebra.smul_def]
      exact hunit
    let P : C →+ B := {
      toFun := fun f => push (f cycle)
      map_zero' := map_zero push
      map_add' := fun f g => map_add push (f cycle) (g cycle) }
    obtain ⟨s, c, h⟩ := bigJFixed_chow_moments u hu w P
    have jump (k : ℤ) : shift k (moving j k) =
        (↑(w ^ (-k - 1)) : ℂ) • P (↑(u ^ (-k - 1)) : C) := heval ψ hψ k
    refine ⟨s, c, fun k => (jump k).trans ((h k).trans ?_)⟩
    exact Finset.sum_congr rfl fun l _ =>
      congrArg (fun z : B => c l • z) (jump (k - ((l : ℤ) + 1))).symm)
  have hsplit (k : ℤ) (hk : k < 0) : output k = total k +
      bigJFixed_stageOutput (novikovDegree Y) ω degx pos b δ bd n (t n) restrict (C true)
        (-k-1).toNat :=
    (houtput k hk).trans (congrArg (· + _) (hmoving k hk))
  have poly : t n ∈ Submodule.span ℂ
      {u | ∃ (k : ℕ) (s : EulerStage ω degx pos n) (v : Fin N →₀ ℂ),
        u = (HahnSeries.single (k : ℤ) s : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v} := by
    refine Submodule.span_mono ?_ (hteven n)
    rintro u ⟨d,m,l,k,v,_,hu⟩
    exact ⟨k,_,v,hu⟩
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.1 (bigJFixed_stage_tail (novikovDegree Y)
    ω degx pos b δ bd (map_add (energyOnEffectiveNumericalClasses Y.over.hom A)) t htcomp ht0 n
    ((ampleEnergy_nonneg_and_finite Y.over.hom A ha).2 _) poly restrict (C true)
    (bigJFixed_scalar_tail Y b C hC))
  have hcmp := bigJFixed_stage_restriction ω degx pos
    (fun m => (ampleEnergy_nonneg_and_finite Y.over.hom A ha).2 m) hp
    F (Point.continuousMap i) heq fam a e f hinfty he hf n total
    (by simpa only [total, map_sum, shift] using hrec)
    ⟨-(L : ℤ), fun k hk => by
      have hk' : k < 0 := by omega
      change ambient k = total k
      rw [hneg k hk', hsplit k hk', hL _ (by omega), add_zero]⟩
  have hinput : ∀ k : ℤ, 0 ≤ k → eulerLoopCoeff ω degx pos H n k (τ n) =
      input k - total k := by
    intro k hk
    rw [hcoeff, ite_eq_left hk, map_sub, hcmp]
    change ambient k - total k - eulerLoopCoeff ω degx pos H n k z = _
    rw [hpos k hk]
    abel
  have hs : (stable ∩ Function.support (term (τ n))).Finite :=
    fixedEulerJTerm_finite_support F Y i A ha pos degx Wt hw V φ deg τ ht hzero n
  have fixed :=
    bigJFixed_gluing Y A ha F i hi hw V hv degx pos hp φ deg hd heq b δ bd hb hbd
      t htcomp hteven ht0 n restrict hrestrict C hC
      (fun idx => ⟨_, hc 3 0 (Or.inr le_rfl) idx (fun _ => 0), hthree idx⟩) total
      (by simpa only [total, map_sum, shift] using hrec) hmoving τ ht hzero
      (fun l => hinput l (by omega)) hs
  intro k hk
  rw [hcmp]
  change _ = ambient k - total k
  rw [hneg k hk, hsplit k hk,
    add_sub_cancel_left]
  erw [fixed (-k-1).toNat, Finset.sum_filter,
    eulerJStage_negative_coeff _ _ _ _ _ _ _ _ _ _ _ _ (hpτ n) k hk]
  split
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [eulerJTerm_def]
    dsimp only
    rw [bigJFixed_last_power _ _ _ _ _ _ _ _ hk]
    split
    · rename_i he
      rw [← he]
    · rfl
  · rename_i h
    exact (h hs).elim

end HodgeAtoms
