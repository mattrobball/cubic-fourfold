module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_basis
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_classes_given_geometry
import HodgeAtoms.Nodes.«def».projective_variety
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.smoothCenterBlowupVariety_over
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators DirectSum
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
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- A nonzero coefficient of `λ ^ k` in the coordinate of a homogeneous class along a
homogeneous basis element over `ℂ [λ]` occurs only in the degree of the class. -/
theorem masterFourierBlowupBasisLifts_repr_coeff {Idx : Type} [Finite Idx] {B : ℕ → Type}
    [∀ n, AddCommGroup (B n)] [∀ n, Module ℂ (B n)] [Module (Polynomial ℂ) (⨁ n, B n)]
    (hcompat : ∀ (c : ℂ) (y : ⨁ n, B n), (Polynomial.C c) • y = c • y)
    (b : Module.Basis Idx (Polynomial ℂ) (⨁ n, B n)) (deg : Idx → ℕ)
    (hshift : ∀ (a : Idx) (j : ℕ), ∃ w : B (deg a + 2 * j),
      ((Polynomial.X : Polynomial ℂ) ^ j) • b a = DirectSum.of _ (deg a + 2 * j) w)
    (n : ℕ) (x : ⨁ m, B m) (hx : ∀ m, m ≠ n → x m = 0)
    (a : Idx) (k : ℕ) (hk : ((b.repr x) a).coeff k ≠ 0) : deg a + 2 * k = n := by
  haveI : DecidableEq Idx := Classical.decEq Idx
  have hterm : ∀ (g : (Σ _ : Idx, ℕ) → ℂ) (q : Σ _ : Idx, ℕ),
      b.repr (g q • ((Polynomial.X : Polynomial ℂ) ^ q.2) • b q.1) =
        (Polynomial.C (g q) * (Polynomial.X : Polynomial ℂ) ^ q.2) • (Finsupp.single q.1 1) := by
    intro g q
    rw [← hcompat (g q) (((Polynomial.X : Polynomial ℂ) ^ q.2) • b q.1), ← mul_smul,
      map_smul, Module.Basis.repr_self]
  have hindep : LinearIndependent ℂ
      (fun p : Σ _ : Idx, ℕ => ((Polynomial.X : Polynomial ℂ) ^ p.2) • b p.1) := by
    rw [linearIndependent_iff']
    intro s g hg p hp
    have htc : ∀ q : Σ _ : Idx, ℕ,
        ((b.repr (g q • ((Polynomial.X : Polynomial ℂ) ^ q.2) • b q.1)) p.1).coeff p.2 =
          if q = p then g q else 0 := by
      intro q
      rw [hterm g q]
      by_cases hq : q = p
      · subst hq
        simp [Finsupp.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul_X_pow]
      · rw [if_neg hq]
        by_cases hq1 : q.1 = p.1
        · have hq2 : q.2 ≠ p.2 := fun h => hq (Sigma.ext hq1 (heq_of_eq h))
          simp [Finsupp.smul_apply, hq1, smul_eq_mul, Polynomial.coeff_C_mul_X_pow,
            Ne.symm hq2]
        · simp [Finsupp.smul_apply, Finsupp.single_apply, hq1]
    have hcoeff : ((b.repr (∑ q ∈ s, g q • ((Polynomial.X : Polynomial ℂ) ^ q.2) • b q.1))
        p.1).coeff p.2 = g p := by
      rw [map_sum]
      simp only [Finsupp.finsetSum_apply, Polynomial.finsetSum_coeff, htc, Finset.sum_ite_eq',
        if_pos hp]
    rw [hg] at hcoeff
    simp only [map_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at hcoeff
    exact hcoeff.symm
  by_contra hne
  haveI : Fintype Idx := Fintype.ofFinite Idx
  have hexp : x = ∑ a' : Idx, ∑ j ∈ ((b.repr x) a').support,
      ((b.repr x) a').coeff j • (((Polynomial.X : Polynomial ℂ) ^ j) • b a') := by
    conv_lhs => rw [← b.sum_repr x]
    apply Finset.sum_congr rfl
    intro a' _
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow ((b.repr x) a')]
    simp only [Finset.sum_smul, mul_smul, hcompat]
  have hπfam : ∀ (a' : Idx) (j : ℕ),
      (DirectSum.lof ℂ ℕ B (deg a + 2 * k) ∘ₗ DirectSum.component ℂ ℕ B (deg a + 2 * k))
        (((Polynomial.X : Polynomial ℂ) ^ j) • b a') =
      if deg a' + 2 * j = deg a + 2 * k then ((Polynomial.X : Polynomial ℂ) ^ j) • b a' else 0 := by
    intro a' j
    obtain ⟨w, hw⟩ := hshift a' j
    rw [hw]
    by_cases h : deg a' + 2 * j = deg a + 2 * k
    · rw [if_pos h, ← h]
      show (DirectSum.of B (deg a' + 2 * j)) (((DirectSum.of B (deg a' + 2 * j)) w)
        (deg a' + 2 * j)) = (DirectSum.of B (deg a' + 2 * j)) w
      rw [DirectSum.of_eq_same]
    · rw [if_neg h]
      show (DirectSum.of B (deg a + 2 * k)) (((DirectSum.of B (deg a' + 2 * j)) w)
        (deg a + 2 * k)) = 0
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
  have hπx : (DirectSum.lof ℂ ℕ B (deg a + 2 * k) ∘ₗ
      DirectSum.component ℂ ℕ B (deg a + 2 * k)) x = 0 := by
    simp only [LinearMap.comp_apply]
    rw [show (DirectSum.component ℂ ℕ B (deg a + 2 * k)) x = x (deg a + 2 * k) from rfl,
      hx _ hne, map_zero]
  rw [hexp] at hπx
  simp only [map_sum, map_smul, hπfam, smul_ite, smul_zero, ← Finset.sum_filter] at hπx
  have hπx' : (∑ q ∈ Finset.univ.sigma (fun a' => ((b.repr x) a').support.filter
        (fun j => deg a' + 2 * j = deg a + 2 * k)),
      ((b.repr x) q.1).coeff q.2 • (((Polynomial.X : Polynomial ℂ) ^ q.2) • b q.1)) = 0 :=
    (Finset.sum_sigma' Finset.univ
      (fun a' => ((b.repr x) a').support.filter (fun j => deg a' + 2 * j = deg a + 2 * k))
      (fun a' j => ((b.repr x) a').coeff j •
        (((Polynomial.X : Polynomial ℂ) ^ j) • b a'))).symm.trans hπx
  have hmem : (⟨a, k⟩ : Σ _ : Idx, ℕ) ∈ Finset.univ.sigma (fun a' => ((b.repr x) a').support.filter
      (fun j => deg a' + 2 * j = deg a + 2 * k)) := by
    simp [Polynomial.mem_support_iff, hk]
  exact hk (linearIndependent_iff'.mp hindep _
    (fun q : Σ _ : Idx, ℕ => ((b.repr x) q.1).coeff q.2) hπx' ⟨a, k⟩ hmem)

/-- Every ordinary class on the blowup is the Kirwan image of a class in the equivariant
cohomology of the master blowup in the same degree. -/
theorem masterFourierBlowupBasisLifts_kirwan_surjective {X : Over S}
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) (n : ℕ)
    (y : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    ∃ x : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) n,
      ConcreteCategory.hom (kirwanMapXTilde h n) x = y := by
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  have hf' : ∀ (t : ℂˣ) (xt : ComplexPoint Bl[X,I]),
      Point.continuousMap g.special (t • xt) = t • Point.continuousMap g.special xt :=
    fun t xt => masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp) t xt
  have hcomp : ∀ (u : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ) (m : ℕ),
      ((borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hf' u) m) =
        (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hf' m).hom (u m) := by
    intro u
    induction u using DirectSum.induction_on with
    | zero =>
        intro m
        simp
    | of k a =>
        intro m
        rw [← DirectSum.lof_eq_of ℂ, borelCohomologyRingPullback_apply_of]
        by_cases hkm : k = m
        · subst hkm
          simp [DirectSum.lof_eq_of]
        · simp only [DirectSum.lof_eq_of]
          rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkm),
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkm), map_zero]
    | add u v hu hv =>
        intro m
        rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hu m, hv m, map_add]
  obtain ⟨f, hf⟩ := (masterBorelBlowupCoordinates X I r hr hcodim g).2.1
    (ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
      (DirectSum.of (fun q => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) n y))
  have hproj : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special)
        hf' n).hom (f n) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) n) n).hom y := by
    have h1 : (((masterBorelRestriction (R := ℂ) X I g f).2.2) n) =
        ((ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
          (DirectSum.of (fun q => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) n y)) n) :=
      congrArg (fun z : BorelCohomologyRing (ComplexPoint Bl[X,I]) ℂ => z n) hf
    rw [masterBorelRestriction_apply X I g f] at h1
    have h2 : ((ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
        (DirectSum.of (fun q => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) n y)) n) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) n) n).hom y := by
      have h3 := congrArg (fun z : BorelCohomologyRing (ComplexPoint Bl[X,I]) ℂ => z n)
        (ordinaryToBorelCohomology_apply_of (ComplexPoint Bl[X,I]) (fun _ _ => rfl) n y)
      exact h3.trans (DirectSum.of_eq_same n _)
    exact (hcomp f n).symm.trans (h1.trans h2)
  letI := h.ordinaryAmbientSmooth
  letI := h.ordinaryAmbientHausdorff
  letI := h.ordinaryAmbientSecondCountable
  refine ⟨f n, ?_⟩
  refine Eq.trans ?_ (kirwanMapXTilde_spec_projection h n
    (complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
      (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
        g.ordinaryCartier.toInvertibleSheaf.dual)) y)
  rw [kirwanMapXTilde_eq_borelRestriction_comp_espec h n hf']
  change (((DirectSum.toModule ℂ {j : ℕ // j ≤ n ∧ 2 * j ≤ n}
      ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n)
      (fun j => ((TopCat.of (ComplexPoint Bl[X,I])).singularCup ℂ
        (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (n - 2 * j.1) (2 * j.1) n
        (by have hj := j.2.2; omega)).flip
        ((singularCohomologyCupPower (TopCat.of (ComplexPoint Bl[X,I]))
          (complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
            (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
              g.ordinaryCartier.toInvertibleSheaf.dual))).val j.1))).comp
    ((kunnethMapBijective (ComplexPoint Bl[X,I]) (fun _ _ => rfl) ℂ
      (RingEquiv.refl ℂ)).choose n n).symm.toLinearMap)
    ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special)
      hf' n).hom (f n))) = _
  rw [hproj]
  rfl

/-- A coefficient family supported in a cone, with no repeated odd variable and with
homogeneous coefficients of one total degree, placed at second exponent `0` and zero
elsewhere, lies in the corresponding Fourier target positive piece. -/
theorem masterFourierBlowupBasisLifts_mem_targetLift {F Λ J : Type} [TopologicalSpace F] [Zero Λ]
    (Ct : Set Λ) (wt : Λ → ℤ) (θ : J → ℤ) (w : ℤ)
    (v : Λ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ))
    (hv : ∀ l m k n, ((v l m).coeff k) n ≠ 0 →
      l ∈ Ct ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
      (n : ℤ) + 2 * (k : ℤ) + wt l + m.sum (fun j e => (e : ℤ) * θ j) = w) :
    ∃ a : fourierTargetPositivePiece F Λ J (fun l => l.1 ∈ Ct ∧ l.2 = 0)
        (fun l => wt l.1) θ w,
      a.val (0, 0) 0 = v 0 0 ∧ ∀ l m, a.val (l, 0) m = v l m := by
  classical
  have hzero : ∀ (l : Λ) (m : J →₀ ℕ), (l ∉ Ct ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → v l m = 0 := by
    intro l m hl
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k, (v l m).coeff k ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hne (Polynomial.ext fun k => by rw [hcon k]; simp)
    obtain ⟨n, hn⟩ : ∃ n, ((v l m).coeff k) n ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hk
      ext n
      simpa using hcon n
    obtain ⟨hlCt, hodd, -⟩ := hv l m k n hn
    rcases hl with h | ⟨j, hjodd, hj⟩
    · exact h hlCt
    · have hj1 := hodd j hjodd
      omega
  refine ⟨⟨fun l m => if l.2 = 0 then v l.1 m else 0, ?_⟩, ?_, ?_⟩
  · rw [mem_fourierTargetPositivePiece_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro l m hl
      show (if l.2 = 0 then v l.1 m else 0) = 0
      by_cases h2 : l.2 = 0
      · rw [if_pos h2]
        apply hzero
        rcases hl with h | h
        · exact Or.inl (fun hCt => h ⟨hCt, h2⟩)
        · exact Or.inr h
      · rw [if_neg h2]
    · intro l m
      refine ⟨0, fun k hk => ?_⟩
      show (if (l, k).2 = 0 then v (l, k).1 m else 0) = 0
      rw [if_neg (show ¬(k = 0) by omega)]
    · intro l m k n hn
      have h2 : l.2 = 0 := by
        by_contra hne2
        rw [if_neg hne2] at hn
        simp at hn
      rw [if_pos h2] at hn
      obtain ⟨-, -, hdeg⟩ := hv l.1 m k n hn
      omega
  · show (if ((0, 0) : Λ × ℤ).2 = 0 then v ((0, 0) : Λ × ℤ).1 0 else 0) = v 0 0
    rw [if_pos rfl]
  · intro l m
    show (if ((l, 0) : Λ × ℤ).2 = 0 then v ((l, 0) : Λ × ℤ).1 m else 0) = v l m
    rw [if_pos rfl]

/-- On the degeneration geometry of a smooth projective complex variety and a smooth
integral center of codimension at least two, the exceptional hyperplane classes exist. -/
theorem masterFourierBlowupBasisLifts_nonempty_hyperplaneClasses
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    Nonempty (DegenerationHyperplaneClasses g) :=
  hyperplaneClassesGivenGeometry X.over ⟨inferInstance, inferInstance⟩ I r hr codimension g

/-- The blowup has a finite homogeneous basis whose elements are Kirwan images of
homogeneous equivariant lifts on the master blowup. -/
@[blueprint "master_fourier_blowup_basis_lifts"]
theorem masterFourierBlowupBasisLifts_exists_basis_lifts
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hhyper : DegenerationHyperplaneClasses g) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    ∃ (K : ℕ) (β : Module.Basis (Fin K) ℂ
          (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
        (lifts : Fin K → BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
        (deg : Fin K → ℕ),
      (∀ i n, n ≠ deg i → (lifts i) n = 0 ∧ (β i) n = 0) ∧
      (∀ i, ConcreteCategory.hom (kirwanMapXTilde hhyper (deg i)) ((lifts i) (deg i)) =
        (β i) (deg i)) := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  obtain ⟨K, β, deg, hβ⟩ := exists_homogeneous_basis_ordinaryCohomologyRing
    (smoothCenterBlowupVariety X I r hr codimension)
  have hsurj : ∀ i, ∃ x : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) (deg i),
      ConcreteCategory.hom (kirwanMapXTilde hhyper (deg i)) x = ((β i) (deg i)) :=
    fun i => masterFourierBlowupBasisLifts_kirwan_surjective (X := X.over) I r hr codimension g
      hhyper (deg i) ((β i) (deg i))
  choose x0 hx0 using hsurj
  refine ⟨K, β, fun i => DirectSum.of _ (deg i) (x0 i), deg, ?_, ?_⟩
  · intro i n hn
    refine ⟨?_, ?_⟩
    · show ((DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint W[X.over,I]) k : Type)) (deg i) (x0 i)) n) = 0
      simp [DirectSum.of_apply, Ne.symm hn]
    · obtain ⟨xi, hxi⟩ := hβ i
      rw [hxi]
      simp [DirectSum.of_apply, Ne.symm hn]
  · intro i
    rw [DirectSum.of_eq_same]
    exact hx0 i

open scoped Classical in
/-- For homogeneous lifts of a basis of the blowup, the constant inputs have rational
representatives whose blowup solution values have the basis elements as leading terms,
are supported in the chamber cone without repeated odd variables, and are homogeneous
of the degrees of the basis elements. -/
theorem masterFourierBlowupBasisLifts_exists_vt
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (hhyper : DegenerationHyperplaneClasses g) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI := g.action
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
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let slice (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω) (d : D) (m : M) :
        LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff
        ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
          ⟨masterBlowupCurveEquiv X.over I d.val,
            masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ),
        GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
        ∀ (K : ℕ) (β : Module.Basis (Fin K) ℂ
            (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
          (lifts : Fin K → H) (deg : Fin K → ℕ),
          (∀ i n, n ≠ deg i → (lifts i) n = 0 ∧ (β i) n = 0) →
          (∀ i, ConcreteCategory.hom (kirwanMapXTilde hhyper (deg i)) ((lifts i) (deg i)) =
            (β i) (deg i)) →
          P.blowup.primary 0 0 = 0 →
          ∃ (vt : Fin K → Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
            (R : Fin K → M → localizedRationalGiventalSpace X.over I r hr codimension g ω)
            (bt : Fin K → Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
            (bx : Fin K → Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
            (cz : Fin K → Fin (r - 1) → (Λ × ℤ) → M → ℤ →
              OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
            (∀ i, vt i 0 0 = Polynomial.C (β i) ∧ ∀ l m k n, ((vt i l m).coeff k) n ≠ 0 →
              l ∈ Ct ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
              (n : ℤ) + 2 * (k : ℤ) + wt l + m.sum (fun j e => (e : ℤ) * θ j) = (deg i : ℤ)) ∧
            ∀ i, MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
                ((deg i : ℕ) : ℤ)
                (fun d m => if d = 0 ∧ m = 0 then
                  Finsupp.mapDomain (fun a => (a, 0)) (b.repr (lifts i)) else 0) (R i) ∧
              MasterFourierImages X I r hr codimension g M (slice (R i)) (bx i) (bt i) (cz i) ∧
              OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary
                (vt i) (bt i) := by
  intro F A H J M Λ D lat Ct wt Xt Z ex slice b one degree hb1 hbdeg θ P hP K β lifts deg
    hlift hkir hprim
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  have hcompat_b : ∀ (c : ℂ) (y : H), (Polynomial.C c) • y = c • y := by
    intro c y
    show (Polynomial.aeval (borelLambda F ℂ) (Polynomial.C c)) * y = c • y
    rw [Polynomial.aeval_C, Algebra.smul_def]
  have hshift_b : ∀ (a' : Fin N) (j : ℕ),
      ∃ w : (borelCohomology (ModuleCat.of ℂ ℂ) F (degree a' + 2 * j) : Type),
        ((Polynomial.X : Polynomial ℂ) ^ j) • b a' =
          DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type))
            (degree a' + 2 * j) w := by
    intro a' j
    obtain ⟨u, hu⟩ : ∃ u : (borelCohomology (ModuleCat.of ℂ ℂ) F (degree a') : Type),
        b a' = DirectSum.of _ (degree a') u := by
      refine ⟨(b a') (degree a'), ?_⟩
      ext m
      by_cases hm : m = degree a'
      · subst hm
        simp [DirectSum.of_eq_same]
      · rw [hbdeg a' m hm, DirectSum.of_eq_of_ne _ _ _ hm]
    obtain ⟨c, hc⟩ := borelLambda_degree_two F ℂ
    have hpow : ∀ j, ∃ w : (borelCohomology (ModuleCat.of ℂ ℂ) F (2 * j) : Type),
        (borelLambda F ℂ) ^ j =
          DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (2 * j) w := by
      intro j
      induction j with
      | zero =>
          refine ⟨(1 : H) 0, ?_⟩
          ext m
          rw [pow_zero, DirectSum.one_def]
          by_cases hm : m = 0
          · subst hm; simp
          · simp [hm, Ne.symm hm, DirectSum.of_apply]
      | succ j ih =>
          obtain ⟨w, hw⟩ := ih
          show ∃ w : (borelCohomology (ModuleCat.of ℂ ℂ) F (2 * j + 2) : Type),
            (borelLambda F ℂ) ^ (j + 1) =
              DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type))
                (2 * j + 2) w
          refine ⟨GradedMonoid.GMul.mul (A := fun k =>
            (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) w c, ?_⟩
          rw [pow_succ, hw, hc, DirectSum.of_mul_of]
    obtain ⟨wj, hwj⟩ := hpow j
    rw [show degree a' + 2 * j = 2 * j + degree a' from add_comm _ _]
    refine ⟨GradedMonoid.GMul.mul (A := fun k =>
      (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) wj u, ?_⟩
    show (Polynomial.aeval (borelLambda F ℂ) ((Polynomial.X : Polynomial ℂ) ^ j)) * b a' = _
    rw [map_pow, Polynomial.aeval_X, hwj, hu, DirectSum.of_mul_of]
  have hweight : ∀ i, FourierPositiveInputWeight
      (fun d : D => wt (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))) θ degree
      (((deg i : ℕ) : ℤ))
      (fun d m => if d = 0 ∧ m = 0 then
        Finsupp.mapDomain (fun a => (a, 0)) (b.repr (lifts i)) else 0) := by
    intro i
    rw [fourierPositiveInputWeight_iff]
    refine ⟨?_, ?_⟩
    · intro d m hm
      by_cases hd : d = 0 ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := hd
        obtain ⟨j, -, hj⟩ := hm
        simp at hj
      · rw [if_neg hd]
    · intro d m a z k hk
      by_cases hd : d = 0 ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := hd
        have hz : z = 0 ∧ ((b.repr (lifts i)) a).coeff k ≠ 0 := by
          by_cases hz0 : z = 0
          · refine ⟨hz0, ?_⟩
            have hinj : Function.Injective (fun a : Fin N => (a, (0 : ℕ))) := by
              intro a b h
              simpa using congrArg Prod.fst h
            rw [if_pos (⟨rfl, rfl⟩ : (0 : D) = 0 ∧ (0 : M) = 0), hz0] at hk
            simp only [Finsupp.mapDomain_apply_of_injective hinj] at hk
            exact hk
          · exfalso
            rw [if_pos (⟨rfl, rfl⟩ : (0 : D) = 0 ∧ (0 : M) = 0)] at hk
            have h0 : Finsupp.mapDomain (fun a => (a, 0)) (b.repr (lifts i)) (a, z) = 0 := by
              rw [Finsupp.mapDomain_apply]
              refine Finset.sum_eq_zero fun a' _ => ?_
              show (Finsupp.single (a', (0 : ℕ)) ((b.repr (lifts i)) a')) (a, z) = 0
              rw [Finsupp.single_apply,
                if_neg (fun h => hz0 (by injection h with _ h2; exact h2.symm))]
            rw [h0] at hk
            simp at hk
        obtain ⟨rfl, hk'⟩ := hz
        have hwt0 : wt (lat.1.2.1 (masterBlowupCurveEquiv X.over I (0 : D).val)) = 0 := by
          simp
        have hsum0 : (0 : M).sum (fun j e => (e : ℤ) * θ j) = 0 := by simp
        have hdeg_eq : degree a + 2 * k = deg i :=
          masterFourierBlowupBasisLifts_repr_coeff hcompat_b b degree hshift_b (deg i)
            (lifts i) (fun m hm => (hlift i m hm).1) a k hk'
        rw [hwt0, hsum0]
        simp only [Nat.cast_zero, mul_zero, add_zero, zero_add]
        exact_mod_cast hdeg_eq
      · rw [if_neg hd] at hk
        simp at hk
  choose R hR using (fun i => exists_masterFourierHomogeneousInput X I r hr codimension g ω N
    b degree hbdeg (((deg i : ℕ) : ℤ))
    (fun d m => if d = 0 ∧ m = 0 then
      Finsupp.mapDomain (fun a => (a, 0)) (b.repr (lifts i)) else 0) (hweight i))
  obtain ⟨vx0, vt0, uz0, -, hvalues⟩ := masterFourierHomogeneousInput_values X I r hr codimension
    g ω N b one degree hb1 hbdeg P hP
  choose bx bt cz vx vt uz hval using (fun i => hvalues (((deg i : ℕ) : ℤ))
    (fun d m => if d = 0 ∧ m = 0 then
      Finsupp.mapDomain (fun a => (a, 0)) (b.repr (lifts i)) else 0) (R i) (hR i))
  have hlead : ∀ i, vt i 0 0 = Polynomial.C (β i) := by
    intro i
    have hsupp : ∀ (l : Λ) (m : M), (l ∉ Ct ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → vt i l m = 0 := by
      intro l m hl
      by_contra hne
      obtain ⟨k, hk⟩ : ∃ k, (vt i l m).coeff k ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hne (Polynomial.ext fun k => by rw [hcon k]; simp)
      obtain ⟨n, hn⟩ : ∃ n, ((vt i l m).coeff k) n ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hk
        ext n
        simpa using hcon n
      obtain ⟨hlCt, hodd, -⟩ := (hval i).2.2.2.2.2.1 l m k n hn
      rcases hl with h | ⟨j, hjodd, hj⟩
      · exact h hlCt
      · have hj1 := hodd j hjodd
        omega
    exact masterFourierHomogeneousInput_leading_term X I r hr codimension g ω hhyper N
      b degree hbdeg P hprim (deg i) (lifts i) (fun k hk => (hlift i k hk).1) (β i)
      (fun k hk => (hlift i k hk).2) (hkir i) (R i) (hR i) (bx i) (bt i) (cz i) (vt i)
      (hval i).1 (hval i).2.2.1 hsupp
  refine ⟨vt, R, bt, bx, cz, ?_, ?_⟩
  · intro i
    exact ⟨hlead i, (hval i).2.2.2.2.2.1⟩
  · intro i
    exact ⟨hR i, (hval i).1, (hval i).2.2.1⟩

end HodgeAtoms
