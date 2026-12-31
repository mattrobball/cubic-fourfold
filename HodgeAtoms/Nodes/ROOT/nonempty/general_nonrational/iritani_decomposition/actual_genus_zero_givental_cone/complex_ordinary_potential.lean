module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.NumberTheory.Cyclotomic.Basic

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety) {J : Type*} [LinearOrder J]
  (insertion : J → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (power : J → ℕ)
  (odd : J → Bool)

/-- The coefficient of `Q^d t^m` of the genus-zero ordinary descendant potential
`Σ (Q^d / n!) ⟨t(-ψ_1), …, t(-ψ_n)⟩` at `t(z) = Σ_j t_j φ_j z^(k_j)` with complex insertions `φ_j`,
omitting `d = 0` with `n < 3`. -/
@[blueprint "complex_ordinary_descendant_potential_coefficient"]
def complexOrdinaryPotentialCoefficient (d : effectiveNumericalCurveClasses Y.structureMap)
    (m : J →₀ ℕ) : ℂ := by
  classical
  exact descendantBulkCoefficient odd m fun word =>
    if d = 0 ∧ word.length < 3 then 0 else
      (-1 : ℂ) ^ (word.map power).sum *
        complexDescendantCorrelator Y word.length (fun i => power (word.get i)) d
          (fun i => insertion (word.get i))

/-- For homogeneous insertions, the curve classes contributing to a fixed monomial of the ordinary
descendant potential have at most one Novikov degree, namely the actual Novikov grading
`novikov_ring.actualNovikovGrading` of the graded Novikov ring `novikovRing`: any contributing
class has `2 c_1(T_Y) · d = ∑ j, m j * (degree j + 2 * power j) - 2 * N - 2 * (∑ j, m j) + 6`. -/
@[blueprint "complex_ordinary_potential_degree_support"]
theorem complexOrdinaryPotential_degreeSupport (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (degree : J → ℕ) (_homogeneous : ∀ j, ∃ c, insertion j = DirectSum.of _ (degree j) c)
    (m : J →₀ ℕ) :
    (novikov_ring.actualNovikovGrading Y.over N ''
      Function.support fun d =>
        complexOrdinaryPotentialCoefficient Y insertion power odd d m).Subsingleton := by
  classical
  let L : List J := m.toMultiset.toList
  let expected : ℤ := ((L.map degree).sum : ℤ)
    + 2 * (L.map (fun j => (power j : ℤ))).sum
    - 2 * (N : ℤ) - 2 * (L.length : ℤ) + 6
  intro g₁ hg₁ g₂ hg₂
  obtain ⟨d₁, hd₁, rfl⟩ := hg₁
  obtain ⟨d₂, hd₂, rfl⟩ := hg₂
  have hgrade :
      ∀ d, complexOrdinaryPotentialCoefficient Y insertion power odd d m ≠ 0 →
        novikov_ring.actualNovikovGrading Y.over N d = expected := by
    intro d hd
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.over.hom)
    letI : SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension N Y.over.hom)
    letI : SmoothOfRelativeDimension N Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension N Y.over.hom)
    have hNov :
        novikov_ring.actualNovikovGrading Y.over N d =
          2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) N d :=
      actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree Y.over N d
    have hword : ∃ word : List J,
        word ∈ m.toMultiset.toList.permutations.toFinset ∧
        complexDescendantCorrelator Y word.length (fun i => power (word.get i)) d
          (fun i => insertion (word.get i)) ≠ 0 := by
      have hbulk :
          descendantBulkCoefficient odd m (fun word =>
            if d = 0 ∧ word.length < 3 then (0 : ℂ) else
              (-1 : ℂ) ^ (word.map power).sum *
                complexDescendantCorrelator Y word.length (fun i => power (word.get i)) d
                  (fun i => insertion (word.get i))) ≠ 0 := by
        unfold complexOrdinaryPotentialCoefficient at hd
        simpa using hd
      obtain ⟨word, hmem, heval⟩ :=
        exists_evaluate_ne_zero_of_descendantBulkCoefficient_ne_zero odd m _ hbulk
      refine ⟨word, hmem, ?_⟩
      by_cases hsmall : d = 0 ∧ word.length < 3
      · simp only [hsmall] at heval
        exact absurd rfl heval
      · simp only [hsmall, ite_false] at heval
        intro hcorr
        apply heval
        rw [hcorr]
        exact mul_zero _
    obtain ⟨w, hw, hne⟩ := hword
    have hp : w.Perm L := List.mem_permutations.mp (List.mem_toFinset.mp hw)
    have hex : ∀ i, ∃ c, insertion (w.get i) = DirectSum.of _ (degree (w.get i)) c :=
      fun i => _homogeneous (w.get i)
    choose c hc using hex
    have heq : ((∑ i, degree (w.get i) : ℕ) : ℤ)
        = 2 * ((N : ℤ)
          + numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left) N d
          + (w.length : ℤ) - 3 - ∑ i, ((power (w.get i) : ℕ) : ℤ)) := by
      by_contra hdeg
      have hzero := complexDescendantCorrelator_eq_zero_of_rational_homogeneous_vanishing
        Y w.length (fun i => power (w.get i)) d (fun i => degree (w.get i))
        (fun a => descendantCorrelators_eq_zero_of_homogeneous_degree
          Y N w.length (fun i => power (w.get i)) d (fun i => degree (w.get i)) a hdeg) c
      apply hne
      have htup : (fun i => insertion (w.get i))
          = (fun i => DirectSum.of _ (degree (w.get i)) (c i)) := funext hc
      rw [htup]
      exact hzero
    have hsum : ∀ (α : Type) [AddCommMonoid α] (f : J → α),
        (∑ i, f (w.get i)) = (L.map f).sum := by
      intro α _ f
      rw [← List.sum_ofFn]
      simp only [List.get_eq_getElem]
      rw [List.ofFn_getElem_eq_map, (hp.map f).sum_eq]
    have hdegZ : ((∑ i, degree (w.get i) : ℕ) : ℤ) = ((L.map degree).sum : ℤ) := by
      exact_mod_cast hsum ℕ degree
    have hpow : (∑ i, ((power (w.get i) : ℕ) : ℤ))
        = (L.map (fun j => (power j : ℤ))).sum := hsum ℤ (fun j => (power j : ℤ))
    have hlenZ : (w.length : ℤ) = (L.length : ℤ) := by exact_mod_cast hp.length_eq
    have hexp : expected = ((L.map degree).sum : ℤ)
        + 2 * (L.map (fun j => (power j : ℤ))).sum
        - 2 * (N : ℤ) - 2 * (L.length : ℤ) + 6 := rfl
    rw [hNov, hexp]
    omega
  rw [hgrade d₁ hd₁, hgrade d₂ hd₂]

/-- The coefficient of `t^m` of the genus-zero ordinary descendant potential with homogeneous
complex insertions, as an element of the graded Novikov ring. -/
@[blueprint "complex_ordinary_novikov_potential"]
def complexOrdinaryNovikovPotential (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    (degree : J → ℕ) (homogeneous : ∀ j, ∃ c, insertion j = DirectSum.of _ (degree j) c)
    (m : J →₀ ℕ) : novikovRing ℂ Y.over N A hA := by
  let series : TauCeti.NovikovSeries ℂ _ (energyOnEffectiveNumericalClasses Y.structureMap A) :=
    { coeff := fun d => complexOrdinaryPotentialCoefficient Y insertion power odd d m
      finite_lt := fun b => ((ampleEnergy_nonneg_and_finite Y.structureMap A hA).2 b).subset
        (fun _ h => h.2) }
  refine ⟨series, ?_⟩
  change (novikov_ring.actualNovikovGrading Y.over N '' series.support).Finite
  exact (Set.Subsingleton.finite
    (complexOrdinaryPotential_degreeSupport Y insertion power odd N degree homogeneous
      m)).subset (Set.image_mono fun _ hd => TauCeti.NovikovSeries.mem_support.mp hd)

end HodgeAtoms
