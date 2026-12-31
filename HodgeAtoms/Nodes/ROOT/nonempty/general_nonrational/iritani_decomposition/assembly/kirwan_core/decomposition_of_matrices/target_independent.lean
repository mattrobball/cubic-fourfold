module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.has_bulk_series
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.blowup_ample_curve_weight.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.target_weight.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- Cone-bulk completion packages over a submonoid of a fixed lattice agree when the monoid, the
degree and the weight agree. -/
private theorem coneBulkPackage_congr {Λ : Type} [AddCommGroup Λ] (r : ℤ)
    (d : {a : ℕ // 0 < a} → ℕ) (Q Q' : AddSubmonoid Λ) (deg deg' : Λ →+ ℤ)
    (wt : Q →+ ℝ) (wt' : Q' →+ ℝ) (hwt : ∀ q, 0 ≤ wt q) (hwt' : ∀ q, 0 ≤ wt' q)
    (hQ : Q = Q') (hdeg : deg = deg') (h : ∀ q q', q.1 = q'.1 → wt q = wt' q') :
    let laur := blowupLaurent ℂ r
    (⟨Q, deg.comp Q.subtype, wt, @coneBulkGradedCompletion ℂ inferInstance laur.1 laur.2.1
        laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
        Q inferInstance (deg.comp Q.subtype) wt hwt d⟩ :
      Σ (QW : AddSubmonoid Λ) (degQ : QW →+ ℤ) (eQ : QW →+ ℝ),
        @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
          QW inferInstance degQ eQ d) =
    ⟨Q', deg'.comp Q'.subtype, wt', @coneBulkGradedCompletion ℂ inferInstance laur.1 laur.2.1
        laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
        Q' inferInstance (deg'.comp Q'.subtype) wt' hwt' d⟩ := by
  subst hQ hdeg
  obtain rfl : wt = wt' := AddMonoidHom.ext fun q => h q q rfl
  rfl

/-- The completion package of the target does not depend on the degeneration geometry or on the
action on the projective line. -/
theorem blowupTargetCompletion_independent
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model model' : Σ T : Grp (Over S[ℂ]), ModObj T.X Pline[S[ℂ]]}
    (g : degenerationGeometry X.over I model) (g' : degenerationGeometry X.over I model')
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (d : {a : ℕ // 0 < a} → ℕ) :
    blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim model g ω d =
      blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim model' g' ω d := by
  obtain ⟨hc, hQ, -, -, hdeg⟩ := equivariantCurveLattice_independent X I r hr hcodim g g'
  obtain ⟨wt, hwt, h⟩ := exists_isBlowupAmpleCurveWeight X.over I r hr hcodim g ω
  obtain ⟨wt', hwt', h'⟩ := exists_isBlowupAmpleCurveWeight X.over I r hr hcodim g' ω
  rw [blowupTargetCompletion_eq_of_ampleWeight X.over I r hr hcodim model g ω d wt hwt h,
    blowupTargetCompletion_eq_of_ampleWeight X.over I r hr hcodim model' g' ω d wt' hwt' h']
  exact coneBulkPackage_congr (r : ℤ) d _ _ _ _ wt wt' hwt hwt' hQ hdeg (h.apply_eq h' hc)

/-- Two equal completion packages have the same degree of curve classes. -/
theorem coneBulkPackage_degree {Λ : Type} [AddCommGroup Λ]
    {P : ∀ (QW : AddSubmonoid Λ) (_ : QW →+ ℤ), Type 1}
    (tc tc' : Σ (QW : AddSubmonoid Λ) (degQ : QW →+ ℤ), P QW degQ) (H : tc = tc')
    (c : tc.1) (c' : tc'.1) (hc : c.val = c'.val) : tc.2.1 c = tc'.2.1 c' := by
  subst H
  obtain rfl : c = c' := Subtype.ext hc
  rfl

/-- Two equal completion packages: the isomorphisms from one algebra onto the two completed
algebras have the same coefficients and the same finite bulk supports. -/
theorem coneBulkPackage_transport {Λ : Type} [AddCommGroup Λ] (r : ℤ)
    {d : {a : ℕ // 0 < a} → ℕ} :
    let laur := blowupLaurent ℂ r
    letI := laur.commRing
    letI := laur.algebra
    ∀ (tc tc' : Σ (QW : AddSubmonoid Λ) (degQ : QW →+ ℤ) (eQ : QW →+ ℝ),
        ConeBulkCompletionData ℂ laur.carrier laur.grading QW degQ eQ d) (_ : tc = tc')
      (A : AlgCat.{0} ℂ) (h : A = coneBulkCompletedAlgebra tc.2.2.2)
      (h' : A = coneBulkCompletedAlgebra tc'.2.2.2) (x : A),
      (∀ S, (eqToIso h).toAlgEquiv x ∈ finiteConeBulkCompletion tc.2.2.2 S ↔
        (eqToIso h').toAlgEquiv x ∈ finiteConeBulkCompletion tc'.2.2.2 S) ∧
      ∀ (c : tc.1) (c' : tc'.1), c.val = c'.val → ∀ ν,
        coneBulkCoefficient tc.2.2.2 c ν ((eqToIso h).toAlgEquiv x) =
          coneBulkCoefficient tc'.2.2.2 c' ν ((eqToIso h').toAlgEquiv x) := by
  intro laur tc tc' H A h h' x
  subst H
  refine ⟨fun S => Iff.rfl, fun c c' hc ν => ?_⟩
  obtain rfl : c = c' := Subtype.ext hc
  rfl

/-- Membership and coefficients of an element, read in an equal package. -/
theorem coneBulkPackage_transport_of_eq {Λ : Type} [AddCommGroup Λ] (r : ℤ)
    {d : {a : ℕ // 0 < a} → ℕ} :
    let laur := blowupLaurent ℂ r
    letI := laur.commRing
    letI := laur.algebra
    ∀ (tc tc' : Σ (QW : AddSubmonoid Λ) (degQ : QW →+ ℤ) (eQ : QW →+ ℝ),
        ConeBulkCompletionData ℂ laur.carrier laur.grading QW degQ eQ d) (_ : tc = tc')
      (A : AlgCat.{0} ℂ) (h : A = coneBulkCompletedAlgebra tc.2.2.2)
      (h' : A = coneBulkCompletedAlgebra tc'.2.2.2) (x : A)
      (y : coneBulkCompletedAlgebra tc'.2.2.2) (_ : (eqToIso h').toAlgEquiv x = y),
      (∀ S, y ∈ finiteConeBulkCompletion tc'.2.2.2 S →
        (eqToIso h).toAlgEquiv x ∈ finiteConeBulkCompletion tc.2.2.2 S) ∧
      ∀ (c : tc.1) (c' : tc'.1), c'.val = c.val → ∀ ν m k (z : ℂ),
        laur.presentation.coefficient m k (coneBulkCoefficient tc'.2.2.2 c' ν y) = z →
        laur.presentation.coefficient m k
          (coneBulkCoefficient tc.2.2.2 c ν ((eqToIso h).toAlgEquiv x)) = z := by
  intro laur tc tc' H A h h' x y hy
  subst H
  subst hy
  refine ⟨fun S hS => hS, fun c c' hc ν m k z hz => ?_⟩
  obtain rfl : c = c' := Subtype.ext hc.symm
  exact hz

end HodgeAtoms
