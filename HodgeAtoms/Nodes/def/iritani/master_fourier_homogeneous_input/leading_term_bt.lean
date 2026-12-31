module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.injective
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.api
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_polynomial
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.lambda_directions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.«def».iritani.givental_shift
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- At the exponent `0` and monomial `1`, the blowup Fourier image of the constant input
`x` is the constant Laurent polynomial `β`, the Kirwan image of `x`. -/
theorem masterFourierImages_bt_coeff_zero (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (h : DegenerationHyperplaneClasses g) (N : ℕ) :
    (by
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let M := J →₀ ℕ
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let slice (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω) (d : D) (m : M) :
        LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff
        ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val), ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    exact ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ)
      (n : ℕ) (x : H), (∀ k, k ≠ n → x k = 0) →
      ∀ (β : OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ), (∀ k, k ≠ n → β k = 0) →
        ConcreteCategory.hom (kirwanMapXTilde h n) (x n) = β n →
      ∀ (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω),
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree n
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.mapDomain (fun a => (a, 0)) (b.repr x) else 0) R →
      ∀ (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (cz : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
        MasterFourierImages X I r hr codimension g M (slice R) bx bt cz →
        ∀ z : ℤ, bt 0 0 z = if z = 0 then β else 0 : Prop) := by
  intro F A H J M Λ D lat Xt Z slice b degree n x hx β hβ hkirwan R hR bx bt cz hImages z
  classical
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  have hXt : ∀ (t : ℂˣ) (xt : ComplexPoint Bl[X.over,I]),
      Point.continuousMap g.special (t • xt) = t • Point.continuousMap g.special xt :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl) (iF := g.special) (by simp)
  -- Step 1: the dressed expansion of `slice R 0 0` is the constant coefficient `x`.
  have hdressed := masterFourierHomogeneousInput_dressed X I r hr codimension g ω N
    b degree n _ R hR
  have hseries := (masterFourierDressedSeries_def X I g N b degree _ _ hdressed).2
  have hseries' : BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (slice R 0 0)
      (fun i => if i = 0 then x else 0) := by
    convert hseries using 2
    rename_i i
    rw [if_pos (And.intro rfl rfl)]
    rw [Finsupp.sum_mapDomain_index (fun a => by
      by_cases h : ((a.2 : ℤ)) = i <;> simp [h]) (fun a b₁ b₂ => by
      by_cases h : ((a.2 : ℤ)) = i <;> simp [h, add_smul])]
    by_cases hi : i = 0
    · subst hi
      simp only [Prod.snd, Int.cast_zero, ↓reduceIte]
      rw [Finsupp.sum_fintype _ _ (fun a => zero_smul A (b a))]
      exact (b.sum_repr x).symm
    · have h0i : (0 : ℤ) ≠ i := fun h => hi h.symm
      simp [h0i, hi]
  obtain ⟨_, s, p₀, _hinj, hf00, hcoeff⟩ := (borelLoopExpansionAtInfinity_iff _ _ _ _).mp hseries'
  have hp₀eq : p₀ = (algebraMap (MvPolynomial Bool ℂ)
        (BorelLoopCohomologyRing (ComplexPoint W[X.over,I]) ℂ) s.val) * Polynomial.C x := by
    apply Polynomial.ext
    intro n
    have hn := hcoeff (n : ℤ)
    rw [if_pos (by exact_mod_cast Nat.zero_le n), Int.toNat_natCast] at hn
    rw [← hn, Polynomial.coeff_mul_C, Polynomial.sum_def, Finset.sum_eq_single n]
    · simp
    · intro j _ hjn
      have hne : ((n : ℤ) - (j : ℤ)) ≠ 0 := by
        have hcast : (j : ℤ) ≠ (n : ℤ) := by exact_mod_cast hjn
        omega
      simp [hne]
    · intro hnmem
      simp [Polynomial.notMem_support_iff.mp hnmem]
  have hf00eq : slice R 0 0 =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C x := by
    rw [hf00, hp₀eq, ← Algebra.smul_def, ← TensorProduct.smul_tmul]
    congr 1
    rw [Algebra.smul_def]
    have hmk : Localization.mk (1 : MvPolynomial Bool ℂ) s *
        algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s.val = 1 := by
      rw [mul_comm, Localization.mk_eq_mk'_apply]
      have h := IsLocalization.mk'_spec' (HomogeneousParameterLocalization ℂ) (1 : MvPolynomial Bool ℂ) s
      rwa [map_one] at h
    rw [mul_comm]
    exact hmk
  -- The pullback of `slice R 0 0` to the blowup.
  have hPB : (masterBorelRestrictionHom X.over I g (slice R 0 0)).2.2 =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        Polynomial.C ((masterBorelRestriction X.over I g x).2.2) := by
    have hcomp := congrArg (fun v => v.2.2) (masterBorelRestrictionHom_apply X.over I g (slice R 0 0))
    have h2 : (masterBorelRestrictionHom X.over I g (slice R 0 0)).2.2 =
        localizedBorelPullback (Point.continuousMap g.special) hXt (slice R 0 0) := hcomp
    rw [h2, hf00eq]
    have hpb := congrFun (localizedBorelPullback_eq_lTensor (R := ℂ)
      (Point.continuousMap g.special) hXt)
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C x)
    rw [hpb, LinearMap.lTensor_tmul]
    change (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (borelLoopPullback (Point.continuousMap g.special) hXt (Polynomial.C x)) =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        Polynomial.C ((masterBorelRestriction X.over I g x).2.2)
    rw [borelLoopPullback_apply, Polynomial.map_C]
    congr 1
    congr 1
    exact (congrArg (fun v => v.2.2) (masterBorelRestriction_apply X.over I g x)).symm
  -- The Kirwan evaluation data on the blowup.
  obtain ⟨hD, e, heX, heC, hf⟩ := masterBorelKirwanEvaluation X.over I r hr codimension g h
  have hxof : x = DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint W[X.over,I]) q : Type)) n (x n) := by
    ext k
    by_cases hk : k = n
    · subst hk; simp
    · rw [DirectSum.of_eq_of_ne (β := fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) q : Type)) n k (x n) hk]; exact hx k hk
  have hβof : β = DirectSum.of (fun q => ((TopCat.of (ComplexPoint Xt.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) n (β n) := by
    ext k
    by_cases hk : k = n
    · subst hk; simp
    · rw [DirectSum.of_eq_of_ne (β := fun q => ((TopCat.of (ComplexPoint Xt.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) n k (β n) hk]; exact hβ k hk
  set q : Polynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ) :=
    e.symm ((masterBorelRestriction X.over I g x).2.2) with hqdef
  have hqx : q.eval (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)) = β := by
    have h1 := hf x
    rw [← hqdef] at h1
    have htot : masterKirwanMapTotal X.over I g h x = β := by
      rw [hxof, masterKirwanMapTotal_apply_of X.over I g h n (x n), hkirwan]
      exact hβof.symm
    rw [htot] at h1
    exact h1.symm
  have hA : ∀ q' : Polynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ),
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (e q') =
        q'.eval₂ (embedOrdinaryToLocalized (ComplexPoint Bl[X.over,I])) (localizedLambda _) := by
    intro q'
    induction q' using Polynomial.induction_on' with
    | monomial n a =>
      have h1 : (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          Polynomial.C (ordinaryToBorelCohomology (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) a) =
          embedOrdinaryToLocalized (ComplexPoint Bl[X.over,I]) a :=
        ((embedOrdinaryToLocalized_spec.1 (ComplexPoint Bl[X.over,I]) a).trans
          ((trivialActionLocalizedHom_spec (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl)).1 1 a)).symm
      have h2 : (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          Polynomial.C (borelLambda (ComplexPoint Bl[X.over,I]) ℂ) =
          localizedLambda (ComplexPoint Bl[X.over,I]) := by
        rw [localizedLambda_def, Algebra.TensorProduct.algebraMap_apply']
        congr 1
        exact (borelLoopParamCenterHom_X_true (ComplexPoint Bl[X.over,I])
          ⟨borelLambda (ComplexPoint Bl[X.over,I]) ℂ,
            Subring.mem_center_iff.mpr (fun x => (borelLambda_comm _ ℂ x).symm)⟩).symm
      have hEv : (Polynomial.C a * Polynomial.X ^ n).eval₂
            (embedOrdinaryToLocalized (ComplexPoint Bl[X.over,I]))
            (localizedLambda (ComplexPoint Bl[X.over,I])) =
          embedOrdinaryToLocalized (ComplexPoint Bl[X.over,I]) a *
            localizedLambda (ComplexPoint Bl[X.over,I]) ^ n := by
        rw [Polynomial.eval₂_mul_noncomm, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        · rfl
        · intro k
          by_cases hk : k = n <;> simp [hk, Polynomial.coeff_X_pow]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, heC, heX,
        Polynomial.C_mul, map_pow, hEv]
      calc (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            (Polynomial.C (ordinaryToBorelCohomology (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) a) *
              Polynomial.C (borelLambda (ComplexPoint Bl[X.over,I]) ℂ) ^ n)
          = ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
              Polynomial.C (ordinaryToBorelCohomology (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) a)) *
            ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
              Polynomial.C (borelLambda (ComplexPoint Bl[X.over,I]) ℂ)) ^ n := by
              rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
                one_pow, one_mul]
        _ = embedOrdinaryToLocalized (ComplexPoint Bl[X.over,I]) a *
            localizedLambda (ComplexPoint Bl[X.over,I]) ^ n := by rw [h1, h2]
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, Polynomial.C_add, TensorProduct.tmul_add, Polynomial.eval₂_add, ih₁, ih₂]
  -- Unpack the Fourier images and collapse the discrete sum at `(0, 0)`.
  rw [masterFourierImages_def] at hImages
  dsimp only at hImages
  obtain ⟨exceptional, hexc, -, hbtFDI, -⟩ := hImages
  obtain ⟨units, mode, hunits, hmode, hout⟩ :=
    (fixedDivisorFourierImage_def (ComplexPoint Bl[X.over,I])
      (fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)) (0, ![0, 0, 1]) false
      exceptional (masterNormalFactorXt X.over I g)
      (fun d m => (masterBorelRestrictionHom X.over I g (slice R d m)).2.2) bt).mp hbtFDI
  have hcoord : ∀ (d : effectiveNumericalCurveClasses (W[X.over,I]).hom) (k : ℤ),
      lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) + k • ((0, ![0, 0, 1]) :
        (oneCycleGroup X.over.left ⧸
          (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
          (Fin 3 → ℤ)) = 0 → d = 0 ∧ k = 0 := by
    intro d k hk
    have hz2 : (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)).2 2 = 0 :=
      (equivariantCurveLattice_lambda_directions ℂ X.over I r hr codimension _ g).2 _
    have hk2 := congrFun (congrArg Prod.snd hk) 2
    simp only [Prod.snd_add, Pi.add_apply, Prod.snd_zero, Pi.zero_apply, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul, hz2,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hk2
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hk
    have hk' : lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) = 0 := by
      have h0 : ((0 : ℤ) • ((0, ![0, 0, 1]) :
          (oneCycleGroup X.over.left ⧸
            (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
            (Fin 3 → ℤ))) = 0 := zero_smul ℤ ((0, ![0, 0, 1]) :
          (oneCycleGroup X.over.left ⧸
            (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
            (Fin 3 → ℤ))
      rw [h0, add_zero] at hk
      exact hk
    have hinj := BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr
      codimension _ g
    have h0 : masterBlowupCurveEquiv X.over I d.val = 0 := by
      apply hinj
      rw [map_zero]
      exact hk'
    have hd0 : d.val = 0 := by
      have h := congrArg (masterBlowupCurveEquiv X.over I).symm h0
      simpa using h
    exact ⟨Subtype.ext hd0, hk_eq⟩
  have hbt0 : bt 0 0 z = (mode 0 0 0).coeff z := by
    rw [(hout 0 0 z).2]
    dsimp only
    refine (finsum_eq_single _ (0, 0) ?_).trans ?_
    · intro u hu
      by_cases h : lat.1.2.1 (masterBlowupCurveEquiv X.over I u.1.val) +
          u.2 • ((0, ![0, 0, 1]) : (oneCycleGroup X.over.left ⧸
            (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
            (Fin 3 → ℤ)) = 0
      · exfalso
        exact hu (Prod.ext (hcoord u.1 u.2 h).1 (hcoord u.1 u.2 h).2)
      · exact if_neg h
    · rw [ite_eq_left (by simp)]
  -- The regular Kirwan value of the pullback is `C β`, by uniqueness.
  have hV : RegularFixedDivisorKirwanValue (ComplexPoint Bl[X.over,I]) exceptional
      ((masterBorelRestrictionHom X.over I g (slice R 0 0)).2.2) (LaurentPolynomial.C β) := by
    have hpoly := regularFixedDivisorKirwanPolynomial (ComplexPoint Bl[X.over,I]) exceptional
      (q.map LaurentPolynomial.C)
    have heval : (q.map LaurentPolynomial.C).eval exceptional.val =
        LaurentPolynomial.C β := by
      rw [hexc, Polynomial.eval_map]
      have hcomp : ∀ (q' : Polynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)),
          q'.eval₂ LaurentPolynomial.C (LaurentPolynomial.C
            (DirectSum.of (fun q => ((TopCat.of (ComplexPoint Bl[X.over,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) 2 (masterExceptionalDivisorClass X.over I g))) =
            LaurentPolynomial.C (q'.eval (DirectSum.of (fun q => ((TopCat.of (ComplexPoint Bl[X.over,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) 2 (masterExceptionalDivisorClass X.over I g))) := by
        intro q'
        induction q' using Polynomial.induction_on' with
        | monomial n a => simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial]
        | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      rw [hcomp q, hqx]
      rfl
    rw [heval] at hpoly
    have hev : (q.map LaurentPolynomial.C).eval₂
          (fixedDivisorBorelLaurentEvaluation (ComplexPoint Bl[X.over,I])) (localizedLambda _) =
        (masterBorelRestrictionHom X.over I g (slice R 0 0)).2.2 := by
      rw [Polynomial.eval₂_map]
      have hcomp : (fixedDivisorBorelLaurentEvaluation (ComplexPoint Bl[X.over,I])).comp
          LaurentPolynomial.C = embedOrdinaryToLocalized (ComplexPoint Bl[X.over,I]) :=
        RingHom.ext fun a => (fixedDivisorBorelLaurentEvaluation_spec _).1 a
      rw [hcomp, ← hA q]
      congr 2
      have heq : e q = (masterBorelRestriction X.over I g x).2.2 := by
        rw [hqdef]
        exact e.apply_symm_apply _
      rw [heq]
      exact hPB.symm
    rw [hev] at hpoly
    exact hpoly
  have hmode0 : mode 0 0 0 = LaurentPolynomial.C β := by
    have huniq_gen : ∀ {evB : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)) → LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ}
        {evA : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)) → LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)}
        (hB : ∃ Φ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)) →+* LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ, Function.Injective Φ ∧ ∀ p, Φ p = evB p)
        (hA : ∃ e : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)) →+* LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ), ∀ p, e p = evA p)
        {s₁ s₂ p₁ p₂ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ))}
        (hc : ∀ q, s₁ * q = q * s₁) {v : LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ} {w₁ w₂ : LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)}
        (h₁ : IsUnit (evA s₁)) (h₂ : IsUnit (evA s₂))
        (e₁ : evB s₁ * v = evB p₁) (e₂ : evB s₂ * v = evB p₂)
        (f₁ : evA s₁ * w₁ = evA p₁) (f₂ : evA s₂ * w₂ = evA p₂), w₁ = w₂ := by
      intro evB evA hB hA s₁ s₂ p₁ p₂ hc v w₁ w₂ h₁ h₂ e₁ e₂ f₁ f₂
      obtain ⟨Φ, hΦ, hΦe⟩ := hB
      obtain ⟨e, he⟩ := hA
      obtain rfl : (fun p => Φ p) = evB := funext hΦe
      obtain rfl : (fun p => e p) = evA := funext he
      dsimp only at h₁ h₂ e₁ e₂ f₁ f₂
      have key : s₂ * p₁ = s₁ * p₂ := hΦ (by
        rw [map_mul, map_mul, ← e₁, ← e₂, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hc s₂])
      have h := congrArg e key
      rw [map_mul, map_mul, ← f₁, ← f₂, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hc s₂] at h
      have hu : IsUnit (e (s₂ * s₁)) := by
        rw [map_mul]
        exact h₂.mul h₁
      exact hu.mul_left_cancel h
    have hmap_center : ∀ (s : Polynomial (Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)))) (q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ))),
        s.map (Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ))).val.toRingHom * q =
          q * s.map (Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ))).val.toRingHom := by
      intro s q
      induction s using Polynomial.induction_on' with
      | add s t hs ht => rw [Polynomial.map_add, add_mul, mul_add, hs, ht]
      | monomial n a =>
        induction q using Polynomial.induction_on' with
        | add q r hq hr => rw [add_mul, mul_add, hq, hr]
        | monomial m b =>
          rw [Polynomial.map_monomial, Polynomial.monomial_mul_monomial,
            Polynomial.monomial_mul_monomial, add_comm m n]
          exact congrArg _ (Subalgebra.mem_center_iff.mp a.property b).symm
    have hexists : ∃ Φ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)) →+* LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ, Function.Injective Φ ∧
        ∀ p, Φ p = p.eval₂ (fixedDivisorBorelLaurentEvaluation (ComplexPoint Bl[X.over,I])) (localizedLambda (ComplexPoint Bl[X.over,I])) := by
      let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) := Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
      let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
      have hcomm (a : LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)) : Commute (fixedDivisorBorelLaurentEvaluation (ComplexPoint Bl[X.over,I]) a) (localizedLambda (ComplexPoint Bl[X.over,I])) := by
        have h : Commute (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ)
            (MvPolynomial.X true)) (fixedDivisorBorelLaurentEvaluation (ComplexPoint Bl[X.over,I]) a) := Algebra.commutes _ _
        rw [← localizedLambda_def] at h
        exact h.symm
      refine ⟨Polynomial.eval₂RingHom' (fixedDivisorBorelLaurentEvaluation (ComplexPoint Bl[X.over,I]))
        (localizedLambda (ComplexPoint Bl[X.over,I])) hcomm, ?_, fun _ => rfl⟩
      intro P Q hPQ
      refine sub_eq_zero.mp (fixedDivisorBorelLaurentEvaluation_eval₂_injective (ComplexPoint Bl[X.over,I]) (P - Q) ?_)
      have h : Polynomial.eval₂RingHom' (fixedDivisorBorelLaurentEvaluation (ComplexPoint Bl[X.over,I]))
          (localizedLambda (ComplexPoint Bl[X.over,I])) hcomm (P - Q) = 0 := by
        have h₂ := map_add (Polynomial.eval₂RingHom' (fixedDivisorBorelLaurentEvaluation (ComplexPoint Bl[X.over,I]))
          (localizedLambda (ComplexPoint Bl[X.over,I])) hcomm) (P - Q) Q
        rw [sub_add_cancel, hPQ] at h₂
        exact right_eq_add.mp h₂
      exact h
    have hexists_point : ∀ (point : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ))),
        ∃ e : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)) →+* LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ), ∀ p, e p = p.eval point.val :=
      fun point => ⟨Polynomial.eval₂RingHom' (RingHom.id _) point.val
        fun a => Subalgebra.mem_center_iff.mp point.property a, fun _ => rfl⟩
    have huniq : ∀ (point : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)))
        {v : LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ} {w w' : LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)},
        RegularFixedDivisorKirwanValue (ComplexPoint Bl[X.over,I]) point v w →
        RegularFixedDivisorKirwanValue (ComplexPoint Bl[X.over,I]) point v w' → w = w' := by
      intro point v w w' h1 h2
      obtain ⟨s, p, -, h2s, h3, h4⟩ := (regularFixedDivisorKirwanValue_def (ComplexPoint Bl[X.over,I]) point v w).mp h1
      obtain ⟨s', p', -, h2s', h3', h4'⟩ := (regularFixedDivisorKirwanValue_def (ComplexPoint Bl[X.over,I]) point v w').mp h2
      exact huniq_gen hexists (hexists_point point) (hmap_center s) h2s h2s' h3 h3' h4 h4'
    apply huniq exceptional (hmode 0 0 0)
    have hV' : ((iritaniChernMultiplier (R := Subring.center
          (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ)) units
          (if false then -(0 : ℤ) else 0)).1.1 *
        localizedBorelTranslate (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl) (-(0 : ℤ))
          ((masterBorelRestrictionHom X.over I g (slice R 0 0)).2.2)) =
        (masterBorelRestrictionHom X.over I g (slice R 0 0)).2.2 := by
      simp only [Bool.false_eq_true, ↓reduceIte, neg_zero]
      rw [iritaniChernMultiplier_zero]
      simp only [Units.val_one, Subring.coe_one, one_mul]
      exact (trivialActionLocalizedHom_spec (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl)).2.2.2.1 _
    rw [hV']
    exact hV
  have hcoeffC : ∀ w : ℤ, (LaurentPolynomial.C β).coeff w = if w = 0 then β else 0 := by
    intro w
    rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single]
    simp [Finsupp.single_apply, eq_comm]
  rw [hbt0, hmode0]
  exact hcoeffC z

end HodgeAtoms
