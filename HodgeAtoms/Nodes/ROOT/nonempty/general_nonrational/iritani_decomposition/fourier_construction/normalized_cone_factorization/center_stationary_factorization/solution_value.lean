module

public import HodgeAtoms.Nodes.«def».iritani_actual_center_fourier_factorization
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_divisor_class
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_divisor
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_restrict
import HodgeAtoms.Nodes.«def».iritani.center_substitution.divisor_shift_cancel
import HodgeAtoms.Nodes.«def».iritani.center_substitution.lattice_rank
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_reindex
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase.api
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
import HodgeAtoms.Nodes.«def».iritani.master_center_fourier_identity.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_finish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_pole_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.dressed_unit_eq_j

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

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

/-- The scalar of a branch is nonzero. -/
theorem centerBranchScalar_ne_zero (r : ℕ) (hr : 2 ≤ r) (j : ℕ) :
    Complex.ofReal (qAmplitude r) * qPhase r j ≠ 0 := by
  rw [qAmplitude_def, qPhase_def]
  have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero
    (Real.sqrt_ne_zero'.mpr (by linarith)))) (Complex.exp_ne_zero _)

/-- The branch constant at the center is nilpotent. -/
theorem isNilpotent_masterCenterBranchShift
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (j : Fin (r - 1)) : IsNilpotent (masterCenterBranchShift X I r hr codimension j) := by
  let Z := (masterCenterNormalData X I r hr codimension).1
  rw [masterCenterBranchShift_def]
  refine ⟨TopologicalSpace.dim Z.over.left + 1, ?_⟩
  apply QRR.cohomology_eq_zero Z (2 * (TopologicalSpace.dim Z.over.left + 1)) (by omega)
  rw [DirectSum.ofPow, show 2 * (TopologicalSpace.dim Z.over.left + 1) =
    (TopologicalSpace.dim Z.over.left + 1) • 2 by simp [mul_comm]]
  exact DirectSum.of_mem_summand _ _

open scoped Classical in
/-- The support of a factor pair is in the cone of its pole bound, with a scalar on the
regular part. -/
theorem fourierChartFactors_support_of_bound {F P J : Type} [TopologicalSpace F] [AddCommGroup P]
    {Eff : AddSubmonoid P} {w : P × ℤ → ℤ} {bw : J → ℤ}
    (E : FourierChartFactors F (P × ℤ) J ((Eff : Set P) ×ˢ (Set.univ : Set ℤ)) w bw)
    (bound : P → (J →₀ ℕ) → ℕ) (hb0 : bound 0 0 = 0)
    (hb : ∀ l m k, k < -(bound l m : ℤ) → ¬ ((l, k) = (0, 0) ∧ m = 0) →
      E.primary (l, k) m = 0 ∧ E.regular (l, k) m = 0) (c : ℂ)
    (l : P) (k : ℤ) (m : J →₀ ℕ) (hlk : ¬ (l ∈ Eff ∧ -(bound l m : ℤ) ≤ k)) :
    E.primary (l, k) m = 0 ∧ c • E.regular (l, k) m = 0 := by
  by_cases hl : l ∈ Eff
  · have hne : ¬ ((l, k) = (0, 0) ∧ m = 0) := by
      rintro ⟨h0, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
      exact hlk ⟨hl, by rw [hb0]; simp⟩
    have h1 := hb l m k (not_le.mp fun h => hlk ⟨hl, h⟩) hne
    exact ⟨h1.1, by rw [h1.2, smul_zero]⟩
  · have h1 := E.support (l, k) m (Or.inl fun h => hl h.1)
    exact ⟨h1.1, by rw [h1.2, smul_zero]⟩

/-- The parity of the cohomological degree of a primary coefficient is the parity of the
bulk monomial, if the exponent degrees are even. -/
theorem fourierChartFactors_primary_parity {F P J : Type} [TopologicalSpace F]
    {cone : Set (P × ℤ)} {deg : P → ℤ} (hdeg : ∀ l, Even (deg l)) {bw : J → ℤ}
    (E : FourierChartFactors F (P × ℤ) J cone (fun d => deg d.1 - 2 * d.2) bw)
    (l : P × ℤ) (m : J →₀ ℕ) (n : ℕ) (hn : (E.primary l m) n ≠ 0) :
    Odd n ↔ Odd (m.sum fun a e => (e : ℤ) * bw a) := by
  have h1 := E.primary_degree l m n hn
  obtain ⟨q, hq⟩ := hdeg l.1
  rw [← Int.odd_natCast]
  constructor <;> rintro ⟨u, hu⟩
  · exact ⟨1 - u - q + l.2 - 1, by omega⟩
  · exact ⟨1 - u - q + l.2 - 1, by omega⟩

open scoped Classical in
/-- The convergent value on a branch, written in powers of the original variable: it is the
exponential of the branch constant applied to the normalized center transform. -/
theorem exists_centerStationary_convergentValue
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (hone : frame.basis one = 1)
    (D : IritaniActualCenterFourierFactorization X I r hr codimension g frame)
    {f bx bt cz}
    (hf : MasterFourierDressedSeries X I g N frame.basis frame.degree
      (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) (1 : Polynomial ℂ) else 0) f)
    (himg : MasterFourierImages X I r hr codimension g ((Fin N ×ₗ ℕ) →₀ ℕ) f bx bt cz)
    (j : Fin (r - 1)) :
    ∃ A : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) →
        LaurentPolynomial (OrdinaryCohomologyRing
          (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ),
      (∀ l m z, cz j l m z = (A l m).coeff z) ∧
      OrdinaryFourierSolutionConvergentValue (masterCenterNormalData X I r hr codimension).1
        (fun a => 2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ))
        (masterFourierNovikovExponents X I r hr codimension g).2.2
        (D.factors j).primary
        (fun x m => (Complex.ofReal (qAmplitude r) * qPhase r j.val) • (D.factors j).regular x m)
        (fun x m p =>
          letI : Module ℚ (LaurentPolynomial (OrdinaryCohomologyRing
              (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)) :=
            Module.compHom _ (algebraMap ℚ ℂ)
          ((Complex.ofReal (qAmplitude r) * qPhase r j.val) • (IsNilpotent.exp
            (LaurentPolynomial.C (masterCenterBranchShift X I r hr codimension j) *
              LaurentPolynomial.T (-1)) * A x m)).coeff p) := by
  have hid := D.factorization
  rw [masterCenterFourierIdentity_def] at hid
  obtain ⟨J, hJ, normalized, hN, hj⟩ := hid
  obtain ⟨value, hconv, hval⟩ := hj j
  have hfJ : f = J := masterFourierDressedUnit_eq_jFunction X I g frame one hone f J hf hJ
  have hcz := masterFourierImages_cz_eq_normalized X I r hr codimension g f J bx bt cz normalized
    hfJ himg hN j
  refine ⟨normalized j, hcz, ordinaryFourierSolutionConvergentValue_of_reindex _ _ r hr
    (centerAmplitudePower r hr) _ ?_⟩
  refine cast (congrArg (OrdinaryFourierSolutionConvergentValue _ _ _ _ _) ?_) hconv
  funext x m z
  have h0 := hval x m 0 z
  rw [masterCenterLogPrefactor_mul_branchTransform_coeff, ite_eq_left rfl, ite_eq_left rfl] at h0
  exact h0.symm

open scoped Classical in
/-- The value of the ordinary fundamental solution of the center at the normalized branch
pair is the center transform of the equivariant J-function. -/
theorem centerStationary_solutionValue
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (hone : frame.basis one = 1)
    (D : IritaniActualCenterFourierFactorization X I r hr codimension g frame)
    {f bx bt cz}
    (hf : MasterFourierDressedSeries X I g N frame.basis frame.degree
      (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) (1 : Polynomial ℂ) else 0) f)
    (himg : MasterFourierImages X I r hr codimension g ((Fin N ×ₗ ℕ) →₀ ℕ) f bx bt cz)
    (j : Fin (r - 1)) :
    OrdinaryFourierSolutionValue
      (masterCenterNormalData X I r hr codimension).1
      (fun a => 2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ))
      (masterFourierNovikovExponents X I r hr codimension g).2.2
      (fun d => Complex.exp
        (hScalar r j.val *
          (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℂ)))
      (fun x m => (D.factors j).primary x m -
        (if x = 0 ∧ m = 0 then
          masterCenterBranchShift X I r hr codimension j else 0))
      (D.factors j).regular (cz j) := by
  let Z := (masterCenterNormalData X I r hr codimension).1
  let iZ : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom :=
    smoothOfRelativeDimension_dim Z
  let _ : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.structureMap := iZ
  let _ : IsProper (Z.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Z.over.hom)
  let _ : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
    (Z.over.left ↘ Spec (.of ℂ)) := iZ
  have : Nonempty (Fin N ×ₗ ℕ) := ⟨toLex (one, 0)⟩
  obtain ⟨ρ, hρ, hδ⟩ := exists_masterCenterBranchShift_divisor X I r hr codimension g
  obtain ⟨rk, C, hrk, hEff, hexpEff, hfib, hC⟩ :=
    exists_center_integral_rank X I r hr codimension g
  obtain ⟨bound, hb0, hbadd, hbs, -, -⟩ :=
    exists_centerStationaryPoleBound X I r hr codimension g frame D j
  obtain ⟨A, hA, hconv⟩ :=
    exists_centerStationary_convergentValue X I r hr codimension g frame one hone D hf himg j
  obtain ⟨hadd, -, -, -, hdeg⟩ := centerExponentFacts X I r hr codimension g
  obtain ⟨hex0, hexz⟩ := masterFourierNovikovExponents_center_eq_zero X I r hr codimension g
  obtain ⟨wt, hwt⟩ := exists_exponentWeight
    (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
    (fun a : Fin N ×ₗ ℕ => 2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ))
  refine DivisorShiftedFourierSolutionValue.ordinary_of_scaled_laurent Z _ _ _
    (isNilpotent_masterCenterBranchShift X I r hr codimension j)
    (fun d => ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2) _ _
    (centerBranchScalar_ne_zero r hr j.val) (τ := (D.factors j).primary) (fun l m =>
      ⟨fun h0 h1 => by rw [ite_eq_left ⟨h0, h1⟩]; rfl, fun h0 => by rw [ite_eq_right h0, sub_zero]⟩)
      A hA ?_
  rw [hρ j]
  exact OrdinaryFourierSolutionConvergentValue.divisorShifted Z _
    ⟨⟨(masterFourierNovikovExponents X I r hr codimension g).2.2, hex0⟩, hadd⟩
    (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 rk hrk hEff hexpEff
    hexz hfib C hC wt
    (fun d => (hwt _ _ _).trans ((congrArg (_ + ·) Finsupp.sum_zero_index).trans
      ((add_zero _).trans (hdeg d)))) ρ
    (fun d => (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℚ)) hδ
    (by rw [hex0]; rfl) (hScalar r j.val) bound hb0 hbadd
    ((D.primary_initial j 0 le_rfl).trans ((ite_eq_left rfl).trans (hρ j)))
    (fourierChartFactors_support_of_bound (D.factors j) bound hb0 (fun l m k hk hne => by
      have h1 := hbs l m k hk
      rw [ite_eq_right hne, sub_zero] at h1
      exact h1) _)
    (fourierChartFactors_primary_parity
      (equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g) (D.factors j))
    (by rw [← hρ j]; exact hconv)

end HodgeAtoms
