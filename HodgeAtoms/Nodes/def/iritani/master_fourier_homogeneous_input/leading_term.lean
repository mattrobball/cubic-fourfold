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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading_coeff
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading_term_bt
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_interior_dual_weights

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
/-- The value on the blowup of the constant input given by a homogeneous class has as leading term
the Kirwan image of that class. -/
@[blueprint "master_fourier_homogeneous_input_leading_term"]
theorem masterFourierHomogeneousInput_leading_term (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    exact ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g θ), P.blowup.primary 0 0 = 0 →
      ∀ (n : ℕ) (x : H), (∀ k, k ≠ n → x k = 0) →
      ∀ (β : OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ), (∀ k, k ≠ n → β k = 0) →
        ConcreteCategory.hom (kirwanMapXTilde h n) (x n) = β n →
      ∀ (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω),
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree n
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.mapDomain (fun a => (a, 0)) (b.repr x) else 0) R →
      ∀ (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (cz : Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
        (vt : Λ → M → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
        MasterFourierImages X I r hr codimension g M (slice R) bx bt cz →
        OrdinaryFourierSolutionValue Xt θ ex.2.1 (fun _ => 1) P.blowup.primary vt bt →
        (∀ (l : Λ) (m : M), (l ∉ Ct ∨ ∃ j, Odd (θ j) ∧ 1 < m j) → vt l m = 0) →
        vt 0 0 = Polynomial.C β : Prop) := by
  intro F A H J M Λ D lat QW CX Ct wt coord Xt Z ex slice b degree _hdeg θ P hP0 n x hx β hβ
    hkirwan R hR bx bt cz vt hImages hSol hvt
  classical
  -- A real weight strictly positive on the blowup chamber cone.
  obtain ⟨ℓX, -, -, ℓXt, hℓXt, -⟩ :=
    BlowupCoefficientRings.blowupInteriorDualWeights_exists ℂ X.over I r hr codimension _ g
  let ρ : Λ × M →+ ℝ :=
    { toFun := fun lm => ℓXt lm.1 + (lm.2.sum fun _ e => (e : ℝ))
      map_zero' := by simp
      map_add' := fun a b => by
        have hsum : (a.2 + b.2).sum (fun _ e => (e : ℝ)) =
            a.2.sum (fun _ e => (e : ℝ)) + b.2.sum (fun _ e => (e : ℝ)) := by
          rw [Finsupp.sum_add_index]
          · intro x; simp
          · intro x e₁ e₂; simp [Nat.cast_add]
        simp only [Prod.fst_add, Prod.snd_add, map_add, hsum]
        ring }
  have hsum_nonneg : ∀ m : M, 0 ≤ m.sum (fun _ e => (e : ℝ)) :=
    fun m => Finset.sum_nonneg (fun a _ => Nat.cast_nonneg _)
  obtain ⟨hexCt, hexInj, hex0⟩ :=
    masterFourierNovikovExponents_blowup_mem_ct X I r hr codimension g
  have hτCt : ∀ l m, P.blowup.primary l m ≠ 0 → l ∈ Ct :=
    fun l m hl => by
      by_contra hmem
      exact hl (P.blowup.support l m (Or.inl hmem)).1
  have hexp : ∀ d, d ≠ 0 → 0 < ρ (ex.2.1 d, 0) := by
    intro d hd
    have hpos : 0 < ℓXt (ex.2.1 d) := hℓXt _ (hexCt d) (fun h0 => hd (hexInj d h0))
    have hρ : ρ (ex.2.1 d, 0) = ℓXt (ex.2.1 d) := by
      show ℓXt (ex.2.1 d) + ((0 : M).sum fun _ e => (e : ℝ)) = ℓXt (ex.2.1 d)
      simp
    rw [hρ]; exact hpos
  have hτpos : ∀ l m, P.blowup.primary l m ≠ 0 → 0 < ρ (l, m) := by
    intro l m hl
    have hlCt : l ∈ Ct := hτCt l m hl
    have hρ : ρ (l, m) = ℓXt l + m.sum (fun _ e => (e : ℝ)) := rfl
    rw [hρ]
    by_cases hl0 : l = 0
    · subst hl0
      have hm0 : m ≠ 0 := by
        intro hm
        apply hl
        rw [hm]
        exact hP0
      obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hm0 (Finsupp.ext hcon)
      have hle : (m j : ℝ) ≤ m.sum (fun _ e => (e : ℝ)) := by
        have h := Finsupp.single_le_sum m (g := fun _ e => (e : ℝ))
          (fun a e => Nat.cast_nonneg e) j
        simpa using h
      have hj1 : (1 : ℝ) ≤ (m j : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hj
      simp only [map_zero, zero_add]
      linarith
    · have hpos : 0 < ℓXt l := hℓXt l hlCt hl0
      have hnn := hsum_nonneg m
      linarith
  have hvρ : ∀ l m, vt l m ≠ 0 → 0 ≤ ρ (l, m) := by
    intro l m hl
    have hlCt : l ∈ Ct := by
      by_contra hmem
      exact hl (hvt l m (Or.inl hmem))
    have hρ : ρ (l, m) = ℓXt l + m.sum (fun _ e => (e : ℝ)) := rfl
    rw [hρ]
    by_cases hl0 : l = 0
    · subst hl0
      simp only [map_zero, zero_add]
      exact hsum_nonneg m
    · have hpos : 0 < ℓXt l := hℓXt l hlCt hl0
      have hnn := hsum_nonneg m
      linarith
  have hcoeff := ordinaryFourierSolutionValue_coeff_zero Xt ρ θ ex.2.1 hex0 hexp (fun _ => 1) rfl
    P.blowup.primary hτpos vt hvρ bt hSol
  have hbt := masterFourierImages_bt_coeff_zero X I r hr codimension g ω h N
    b degree n x hx β hβ hkirwan R hR bx bt cz hImages
  apply Polynomial.ext
  intro k
  have hk := hcoeff (k : ℤ)
  rw [if_pos (by exact_mod_cast Nat.zero_le k), Int.toNat_natCast] at hk
  rw [← hk, hbt (k : ℤ)]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [Polynomial.coeff_C]; simp [hk0]

end HodgeAtoms
