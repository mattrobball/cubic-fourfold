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
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight

import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_expansion
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_conv
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_finite
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.tangent_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_degree_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finsupp.Order
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.bulk_family
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.finite_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child2.operators
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.center_bound.api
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
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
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

/-- The Koszul sign depends only on the parities of the bulk weights. -/
@[blueprint "master_fourier_homogeneous_input_values_convolution_sign"]
theorem bulkKoszulSign_congr_odd {J : Type*} [LinearOrder J] {w₁ w₂ : J → ℤ}
    (h : ∀ j, Odd (w₁ j) ↔ Odd (w₂ j)) {m : ℕ} (ℓ : Fin m → J) :
    bulkKoszulSign w₁ ℓ = bulkKoszulSign w₂ ℓ := by
  unfold bulkKoszulSign
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : a < b ∧ Odd (w₁ (ℓ a)) ∧ Odd (w₁ (ℓ b)) ∧ ℓ b < ℓ a
  · rw [if_pos hb, if_pos ⟨hb.1, (h _).mp hb.2.1, (h _).mp hb.2.2.1, hb.2.2.2⟩]
  · rw [if_neg hb, if_neg]
    intro hb2
    exact hb ⟨hb2.1, (h _).mpr hb2.2.1, (h _).mpr hb2.2.2.1, hb2.2.2.2⟩

open scoped Classical in
/-- Conversion of the antidiagonal-sum expansion of a dressed series into the finsum
convolution formula: if `fp` vanishes at monomials repeating an odd bulk variable and
agrees, at squarefree monomials, with the signed double sum over antidiagonals of the
convolutions of `p` with the single-monomial series `s`, then `fp` is the finsum
convolution at every monomial. -/
@[blueprint "master_fourier_homogeneous_input_values_convolution_formula"]
theorem convolution_formula_of_expansion {D B J F : Type*} [AddCommMonoid D]
    [LinearOrder J] [Monoid F] [AddCommGroup F] [Module ℂ F] [DecidableEq D]
    [Finset.HasAntidiagonal D] [Finset.HasAntidiagonal (J →₀ ℕ)]
    (θ θ' : J → ℤ) (hθ : ∀ j, Odd (θ' j) ↔ Odd (θ j)) (ζ : F)
    (fp : D → (J →₀ ℕ) → F) (p : D → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ))
    (sf : B → ℕ → D → (J →₀ ℕ) → F)
    (hzero : ∀ d m, (∃ j, Odd (θ j) ∧ 1 < m j) → fp d m = 0)
    (hexp : ∀ d m, (∀ j, Odd (θ j) → m j ≤ 1) → fp d m =
      ∑ degrees ∈ @Finset.HasAntidiagonal.antidiagonal _ _ inferInstance d,
        ∑ powers ∈ @Finset.HasAntidiagonal.antidiagonal _ _ inferInstance m,
        bulkKoszulSign θ' ((powers.1.toMultiset.sort ++ powers.2.toMultiset.sort).get) •
          ∑ term ∈ (p degrees.1 powers.1).support,
            ∑ k ∈ (p degrees.1 powers.1 term).support,
              ((p degrees.1 powers.1 term).coeff k) •
                ((ζ ^ term.2) * sf term.1 k degrees.2 powers.2)) :
    ∀ d m, fp d m = if ∃ j, Odd (θ j) ∧ 1 < m j then 0 else
      ∑ᶠ s : {s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) // s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m},
        (bulkKoszulSign θ (s.1.2.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.1.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1.1.1 s.1.2.1 q.1).coeff q.2) •
            ((ζ ^ q.1.2) * sf q.1.1 q.2 s.1.1.2 s.1.2.2 : F)) := by
  intro d m
  by_cases hodd : ∃ j, Odd (θ j) ∧ 1 < m j
  · rw [if_pos hodd]
    exact hzero d m hodd
  · rw [if_neg hodd]
    have hsq : ∀ j, Odd (θ j) → m j ≤ 1 := by
      intro j hj
      by_contra hc
      exact hodd ⟨j, hj, by omega⟩
    rw [hexp d m hsq]
    rw [finsum_antidiagonal_eq_sum (fun s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) =>
      bulkKoszulSign θ (s.2.1.toMultiset.sort (fun a b : J => a ≤ b) ++
          s.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get •
        (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1.1 s.2.1 q.1).coeff q.2) •
          ((ζ ^ q.1.2) * sf q.1.1 q.2 s.1.2 s.2.2 : F)))]
    apply Finset.sum_congr rfl
    intro deg _
    apply Finset.sum_congr rfl
    intro pow _
    dsimp only
    have hsign : bulkKoszulSign θ' ((pow.1.toMultiset.sort ++ pow.2.toMultiset.sort).get) =
        bulkKoszulSign θ ((pow.1.toMultiset.sort (fun a b : J => a ≤ b) ++
          pow.2.toMultiset.sort (fun a b : J => a ≤ b)).get) :=
      bulkKoszulSign_congr_odd hθ _
    rw [hsign]
    congr 1
    exact sum_support_eq_finsum (p deg.1 pow.1)
      (fun q k => (ζ ^ q.2) * sf q.1 k deg.2 pow.2)
      (fun q k => ((p deg.1 pow.1 q).coeff k))
      (fun q k hk => Polynomial.notMem_support_iff.mp hk)

open scoped Classical in
open scoped Classical in
/-- The dressed series of a homogeneous positive input vanishes at monomials
repeating an odd bulk variable, since its tangent coefficient does. -/
@[blueprint "master_fourier_homogeneous_input_values_convolution_zero"]
theorem dressedSeries_eq_zero_of_odd (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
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
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let slice (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω) (d : D) (m : M) :
        LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff
        ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val), ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    letI : DecidableEq D := Classical.decEq D
    exact ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let bw (m : M) : ℤ := m.sum (fun j e => (e : ℤ) * θ j)
      -- `nz l m k n`: the degree-`n` part of the `z ^ k` coefficient at `(l, m)` is nonzero.
      let good (cone : Set Λ) (weight : Λ → ℤ) (w : ℤ) (nz : Λ → M → ℕ → ℕ → Prop) : Prop :=
        ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
          (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
      let goodC (cone : Set (Λ × ℤ)) (weight : (Λ × ℤ) → ℤ) (w : ℤ) (nz : (Λ × ℤ) → M → ℕ → ℕ → Prop) : Prop :=
        ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
          (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ),
        ∀ (w : ℤ) (p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ))
          (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω),
          MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
          ∀ d m, (∃ j, Odd (θ j) ∧ 1 < m j) → slice R d m = 0 : Prop) := by
  intro F A H J M Λ D lat QW CX Ct wt coord Xt Z ex slice b one degree hb1 hdeg θ bw good goodC P w p R hintro d m hodd
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction _
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  have hdressed_p : MasterFourierDressedSeries X I g N b degree p (slice R) :=
    masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w p R hintro
  haveI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  obtain ⟨ωf, B, cor, hgeo, hexp⟩ :=
    (masterFourierDressedSeries_iff X I g N b degree p (slice R)).mp hdressed_p
  have hnsq : ¬ ∀ j : J, (fun a : J => decide (degree (ofLex a).1 % 2 = 1)) j = true →
      m j ≤ 1 := by
    intro hall
    obtain ⟨j, hjodd, hjm⟩ := hodd
    have hdeg1 : degree (ofLex j).1 % 2 = 1 := by
      have hoddZ : Odd ((degree j.1 : ℤ)) := by
        have hθj : θ j = 2 - (degree j.1 : ℤ) - 2 * (j.2 : ℤ) := rfl
        rw [hθj] at hjodd
        obtain ⟨k, hk⟩ := hjodd
        exact ⟨-(j.2 : ℤ) - k, by linarith⟩
      have hoddN : Odd (degree j.1) := by exact_mod_cast hoddZ
      exact Nat.odd_iff.mp hoddN
    have hle := hall j (by simp [hdeg1])
    omega
  letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal (W[X.over,I]).hom ωf
  have hcoeff0 : fundamentalSolutionTangentCoefficient B
      (fun a : J => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
      (fun a : J => decide (degree (ofLex a).1 % 2 = 1)) cor b
      (fun a => decide (degree a % 2 = 1)) p d m = fun _ => 0 := by
    funext i
    exact fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree B _ _ cor b _ p d m i
      hnsq
  have hexp' := hexp d m
  rw [hcoeff0] at hexp'
  exact borelLoopExpansionAtInfinity_eq_of_same F ℂ hexp'
    (borelLoopExpansionAtInfinity_zero F ℂ)

open scoped Classical in
/-- The dressed series expansion at squarefree monomials, for the convolution
assembly: the antidiagonal double sum for the dressed series of a homogeneous
positive input in terms of the single-monomial dressed series. -/
@[blueprint "master_fourier_homogeneous_input_values_convolution_expansion"]
theorem dressedSeries_expansion_antidiagonal (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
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
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let slice (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω) (d : D) (m : M) :
        LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff
        ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val), ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    letI : DecidableEq D := Classical.decEq D
    exact ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let bw (m : M) : ℤ := m.sum (fun j e => (e : ℤ) * θ j)
      -- `nz l m k n`: the degree-`n` part of the `z ^ k` coefficient at `(l, m)` is nonzero.
      let good (cone : Set Λ) (weight : Λ → ℤ) (w : ℤ) (nz : Λ → M → ℕ → ℕ → Prop) : Prop :=
        ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
          (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
      let goodC (cone : Set (Λ × ℤ)) (weight : (Λ × ℤ) → ℤ) (w : ℤ) (nz : (Λ × ℤ) → M → ℕ → ℕ → Prop) : Prop :=
        ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
          (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ)
        (sf : Fin N × ℕ → D → M → LocalizedBorelLoopCohomology F ℂ),
        (∀ i k, MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (i, 0) (Polynomial.X ^ k) else 0)
          (sf (i, k))) →
        ∀ (w : ℤ) (p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ))
          (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω),
          MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
          ∀ d m, (∀ j : J, Odd (θ j) → m j ≤ 1) → slice R d m =
      ∑ degrees ∈ @Finset.HasAntidiagonal.antidiagonal _ _
          (effectiveCurveAntidiagonal (W[X.over,I]).hom ((masterBlowup_left X.over I).symm ▸ ω)) d,
        ∑ powers ∈ @Finset.HasAntidiagonal.antidiagonal _ _
          Finsupp.instHasAntidiagonal m,
        bulkKoszulSign (fun j : J => if decide (degree j.1 % 2 = 1) then (1 : ℤ) else 0)
            ((powers.1.toMultiset.sort ++ powers.2.toMultiset.sort).get) •
          ∑ term ∈ (p degrees.1 powers.1).support,
            ∑ k ∈ (p degrees.1 powers.1 term).support,
              ((p degrees.1 powers.1 term).coeff k) •
                ((localizedZ (ComplexPoint W[X.over,I]) ^ term.2) * sf (term.1, k) degrees.2 powers.2) : Prop) := by
  intro F A H J M Λ D lat QW CX Ct wt coord Xt Z ex slice b one degree hb1 hdeg θ bw good goodC P sf hf_a w p R hintro d m hm
  have hdressed_p : MasterFourierDressedSeries X I g N b degree p (slice R) :=
    masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w p R hintro
  haveI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let ωW : AmpleRealDivisorClass W[X.over,I].left := (masterBlowup_left X.over I).symm ▸ ω
  letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal (W[X.over,I]).hom ωW
  have hE := masterFourierDressedSeries_expansion X I g N ωW b degree p
    (slice R) (fun i k => sf (i, k)) hdressed_p (fun i k => hf_a i k) d m (by
      intro j hj
      apply hm j
      have hθj : θ j = 2 - (degree j.1 : ℤ) - 2 * (j.2 : ℤ) := rfl
      have hoddN : Odd (degree j.1) := Nat.odd_iff.mpr hj
      obtain ⟨k, hk⟩ := hoddN
      refine ⟨-(k : ℤ) - (j.2 : ℤ), ?_⟩
      have hkZ : (degree j.1 : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
      rw [hθj]
      linarith)
  exact hE

open scoped TensorProduct

open scoped Classical in
/-- The dressed series of a homogeneous positive input is the finsum
convolution of the input with the single-monomial dressed series: at
squarefree monomials this is the dressed series expansion, converted by
`convolution_formula_of_expansion`; at odd-repeating monomials both sides
vanish, the left by the tangent coefficient vanishing. -/
@[blueprint "master_fourier_homogeneous_input_values_convolution_dressed"]
theorem dressedSeries_convolution_formula (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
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
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let slice (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω) (d : D) (m : M) :
        LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff
        ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val), ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    letI : DecidableEq D := Classical.decEq D
    exact ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let bw (m : M) : ℤ := m.sum (fun j e => (e : ℤ) * θ j)
      -- `nz l m k n`: the degree-`n` part of the `z ^ k` coefficient at `(l, m)` is nonzero.
      let good (cone : Set Λ) (weight : Λ → ℤ) (w : ℤ) (nz : Λ → M → ℕ → ℕ → Prop) : Prop :=
        ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
          (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
      let goodC (cone : Set (Λ × ℤ)) (weight : (Λ × ℤ) → ℤ) (w : ℤ) (nz : (Λ × ℤ) → M → ℕ → ℕ → Prop) : Prop :=
        ∀ l m k n, nz l m k n → l ∈ cone ∧ (∀ j, Odd (θ j) → m j ≤ 1) ∧
          (n : ℤ) + 2 * (k : ℤ) + weight l + bw m = w
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ)
        (sf : Fin N × ℕ → D → M → LocalizedBorelLoopCohomology F ℂ),
        (∀ i k, MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (i, 0) (Polynomial.X ^ k) else 0)
          (sf (i, k))) →
        ∀ (w : ℤ) (p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ))
          (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω),
          MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
          ∀ d m, slice R d m = if ∃ j, Odd (θ j) ∧ 1 < m j then 0 else
            ∑ᶠ s : {s : (D × D) × (M × M) // s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m},
              (bulkKoszulSign θ (s.1.2.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                  s.1.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                (∑ᶠ q : (Fin N × ℕ) × ℕ, ((p s.1.1.1 s.1.2.1 q.1).coeff q.2) •
                  ((localizedZ (ComplexPoint W[X.over,I]) ^ q.1.2) * sf (q.1.1, q.2) s.1.1.2 s.1.2.2 :
                    LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ)) : Prop) := by
  intro F A H J M Λ D lat QW CX Ct wt coord Xt Z ex slice b one degree hb1 hdeg θ bw good goodC P sf hf_a w p R hintro
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction _
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  have hθpar : ∀ j : J,
      Odd ((fun j : J => if decide (degree j.1 % 2 = 1) then (1 : ℤ) else 0) j) ↔
        Odd (θ j) := by
    intro j
    have hdeg : degree j.1 % 2 = 1 ↔ Odd (θ j) := by
      have hθj : θ j = 2 - (degree j.1 : ℤ) - 2 * (j.2 : ℤ) := rfl
      constructor
      · intro h
        have hoddN : Odd (degree j.1) := Nat.odd_iff.mpr h
        obtain ⟨k, hk⟩ := hoddN
        refine ⟨-(k : ℤ) - (j.2 : ℤ), ?_⟩
        have hkZ : (degree j.1 : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
        rw [hθj]
        linarith
      · intro h
        obtain ⟨k, hk⟩ := h
        rw [hθj] at hk
        have hoddZ : Odd ((degree j.1 : ℤ)) := ⟨-(j.2 : ℤ) - k, by linarith⟩
        have hoddN : Odd (degree j.1) := by exact_mod_cast hoddZ
        exact Nat.odd_iff.mp hoddN
    by_cases hj : degree j.1 % 2 = 1
    · have h1 : (fun j : J => if decide (degree j.1 % 2 = 1) then (1 : ℤ) else 0) j = 1 := by
        simp [hj]
      rw [h1]
      simp [hdeg.mp hj]
    · have h0 : (fun j : J => if decide (degree j.1 % 2 = 1) then (1 : ℤ) else 0) j = 0 := by
        simp [hj]
      rw [h0]
      simp [hdeg.not.mp hj]
  haveI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  have hzero := dressedSeries_eq_zero_of_odd X I r hr codimension g ω N b one degree hb1 hdeg P w p R hintro
  have hexpE := dressedSeries_expansion_antidiagonal X I r hr codimension g ω N b one degree hb1 hdeg P sf
    hf_a w p R hintro
  haveI : Algebra ℂ (LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ) :=
    inferInstanceAs (Algebra ℂ (HomogeneousParameterLocalization ℂ ⊗[MvPolynomial Bool ℂ]
      BorelLoopCohomologyRing (ComplexPoint W[X.over,I]) ℂ))
  let ωW : AmpleRealDivisorClass W[X.over,I].left := (masterBlowup_left X.over I).symm ▸ ω
  letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal (W[X.over,I]).hom ωW
  exact convolution_formula_of_expansion θ
    (fun j : J => if decide (degree j.1 % 2 = 1) then (1 : ℤ) else 0) hθpar
    (localizedZ (ComplexPoint W[X.over,I])) (slice R) p (fun i k => sf (i, k)) hzero hexpE

end HodgeAtoms
