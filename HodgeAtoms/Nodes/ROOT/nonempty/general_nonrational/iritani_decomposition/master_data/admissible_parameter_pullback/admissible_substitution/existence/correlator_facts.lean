module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Other.AlgebraicTopology.Singular.CohomologyZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.degree_zero_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.structure_constant_specialization.leaf1.insertion_and_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- A finite sum over an index type of a function supported on a subtype is the sum over the
subtype. -/
private theorem sum_dite_eq_sum_subtype {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    {p : ι → Prop} [DecidablePred p] (f : {t // p t} → M) :
    ∑ t, (if ht : p t then f ⟨t, ht⟩ else 0) = ∑ l, f l := by
  refine (Finset.sum_subset (Finset.filter_subset p Finset.univ) fun t _ ht =>
    dif_neg (by simpa using ht)).symm.trans ?_
  refine (Finset.sum_subtype (Finset.univ.filter p) (F := inferInstance) (p := p) (by simp)
    fun t => if ht : p t then f ⟨t, ht⟩ else 0).trans ?_
  exact Finset.sum_congr rfl fun l _ => dif_pos l.2

variable (Y : SmoothProjectiveComplexVariety) {L : ℕ}
  (φ : Module.Basis (Fin (L + 1)) ℚ
    (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
  (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
  (hunit : φ 0 = DirectSum.of _ 0
    (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))

/-- The reduced structure constants of the quantum product: the correlator coefficient at a
profile of the coordinates that are neither the unit nor divisors, zero when an odd coordinate
has exponent above one. -/
noncomputable def reducedCorrelatorCoefficient (i j k : Fin (L + 1))
    (c : effectiveNumericalCurveClasses Y.over.hom)
    (P : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) : ℂ :=
  if ∀ t, ((deg t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1 then
    bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k c
      (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0)
  else 0

include hφ hunit in
/-- Only the unit has degree zero. -/
theorem quantumBasis_degree_ne_zero (l : Fin (L + 1)) (hl : l ≠ 0) : deg l ≠ 0 := fun h =>
  hl (degreeZero_eq_unit Y L φ deg hφ hunit l h)

/-- The curve degree of a nonzero reduced structure constant and the weights of its bulk
coordinates add up to a number fixed by the three insertions. -/
private theorem reducedCorrelatorCoefficient_weight (i j k : Fin (L + 1))
    (c : effectiveNumericalCurveClasses Y.over.hom)
    (P : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ)
    (h : reducedCorrelatorCoefficient Y φ deg hφ i j k c P ≠ 0) :
    (∀ t, ((deg t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1) ∧
      actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) c +
        ∑ l, (P l : ℤ) * (2 - (deg l.1 : ℤ)) =
      (deg i : ℤ) + deg j + deg k - 2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
  rw [reducedCorrelatorCoefficient] at h
  split_ifs at h with hP
  · refine ⟨hP, ?_⟩
    have hw := bulkCorrelatorCoefficient_degree Y (⇑φ) deg hφ i j k c
      (Finsupp.equivFunOnFinite.symm
        (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0)) h
    refine Eq.trans (congrArg _ ?_) hw
    rw [Finsupp.weight_eq_sum]
    have hs : ∀ t : Fin (L + 1), (Finsupp.equivFunOnFinite.symm
          (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0) : Fin (L + 1) →₀ ℕ) t •
          (2 - (deg t : ℤ)) =
        if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then (P ⟨t, ht⟩ : ℤ) * (2 - (deg t : ℤ)) else 0 := by
      intro t
      rw [Finsupp.equivFunOnFinite_symm_apply_apply]
      split_ifs with ht
      · rw [nsmul_eq_mul]
      · exact zero_nsmul _
    rw [Finset.sum_congr rfl fun t _ => hs t]
    exact (sum_dite_eq_sum_subtype (M := ℤ) (p := fun t => t ≠ 0 ∧ (deg t : ℤ) ≠ 2)
      fun l => (P l : ℤ) * (2 - (deg l.1 : ℤ))).symm
  · exact absurd rfl h

/-- The degree of a curve class is even. -/
private theorem actualNovikovGrading_even (c : effectiveNumericalCurveClasses Y.over.hom) :
    ∃ m : ℤ, actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) c = 2 * m := by
  have hinst : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      Y.structureMap := inferInstanceAs
    (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
  letI : Smooth (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth Y.structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
    (Y.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      Y.structureMap)
  refine ⟨numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left)
    (TopologicalSpace.dim Y.over.left) c, ?_⟩
  simp [actualNovikovGrading, numericalTangentFirstChernDegree,
    Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]

/-- The bidegree of a nonzero reduced structure constant is fixed by the three insertions. -/
theorem reducedCorrelatorCoefficient_degree (i j k : Fin (L + 1)) :
    ∃ w : ℤ × ZMod 2, ∀ c P, reducedCorrelatorCoefficient Y φ deg hφ i j k c P ≠ 0 →
      (actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) c, (0 : ZMod 2)) +
        ∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2},
          P l • ((2 - (deg l.1 : ℤ), ((deg l.1 : ℤ) : ZMod 2)) : ℤ × ZMod 2) = w := by
  refine ⟨((deg i : ℤ) + deg j + deg k - 2 * (TopologicalSpace.dim Y.over.left : ℤ),
    (((deg i : ℤ) + deg j + deg k : ℤ) : ZMod 2)), fun c P h => ?_⟩
  have hw := (reducedCorrelatorCoefficient_weight Y φ deg hφ i j k c P h).2
  obtain ⟨m, hm⟩ := actualNovikovGrading_even Y c
  have h2 : (2 : ZMod 2) = 0 := rfl
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.fst_sum, ← hw]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => nsmul_eq_mul _ _)
  · rw [Prod.snd_add, Prod.snd_sum, zero_add]
    have hc := congrArg (Int.cast : ℤ → ZMod 2) hw
    rw [hm] at hc
    push_cast at hc
    simp only [h2, zero_mul, zero_add, zero_sub, sub_zero, mul_neg, Finset.sum_neg_distrib,
      ZModModule.neg_eq_self] at hc
    have hs : ∀ l, (P l • ((2 - (deg l.1 : ℤ), ((deg l.1 : ℤ) : ZMod 2)) : ℤ × ZMod 2)).2 =
        (P l : ZMod 2) * (deg l.1 : ZMod 2) := fun l =>
      (nsmul_eq_mul _ _).trans (congrArg _ (Int.cast_natCast _))
    rw [Finset.sum_congr rfl fun l _ => hs l]
    push_cast
    exact hc

include hunit in
/-- Each curve class carries finitely many nonzero reduced structure constants. -/
theorem reducedCorrelatorCoefficient_finite (i j k : Fin (L + 1))
    (c : effectiveNumericalCurveClasses Y.over.hom) :
    {P | reducedCorrelatorCoefficient Y φ deg hφ i j k c P ≠ 0}.Finite := by
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = (deg i : ℤ) + deg j + deg k -
      2 * (TopologicalSpace.dim Y.over.left : ℤ) -
      actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) c := ⟨_, rfl⟩
  let B : ℕ := w.natAbs + Fintype.card {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} + 1
  refine (Set.Finite.pi' (fun _ : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} =>
    Set.finite_Iic B)).subset fun P h => ?_
  obtain ⟨hodd, hsum⟩ := reducedCorrelatorCoefficient_weight Y φ deg hφ i j k c P h
  have hterm : ∀ l, (P l : ℤ) ≤ (P l : ℤ) * ((deg l.1 : ℤ) - 2) + 2 := by
    intro l
    have h0 := quantumBasis_degree_ne_zero Y φ deg hφ hunit l.1 l.2.1
    have hP0 : (0 : ℤ) ≤ P l := Int.natCast_nonneg _
    by_cases h1 : deg l.1 = 1
    · have : P l ≤ 1 := hodd l (by rw [h1, Nat.cast_one])
      rw [h1]
      push_cast
      omega
    · have h3 : (3 : ℤ) ≤ deg l.1 := by
        have := l.2.2
        omega
      nlinarith
  have hnn : ∀ l, (0 : ℤ) ≤ (P l : ℤ) * ((deg l.1 : ℤ) - 2) + 1 := by
    intro l
    have h0 := quantumBasis_degree_ne_zero Y φ deg hφ hunit l.1 l.2.1
    have hP0 : (0 : ℤ) ≤ P l := Int.natCast_nonneg _
    by_cases h1 : deg l.1 = 1
    · have : P l ≤ 1 := hodd l (by rw [h1, Nat.cast_one])
      rw [h1]
      push_cast
      omega
    · have h3 : (3 : ℤ) ≤ deg l.1 := by
        have := l.2.2
        omega
      nlinarith
  have htot : ∑ l, ((P l : ℤ) * ((deg l.1 : ℤ) - 2) + 1) =
      -w + Fintype.card {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : ∑ l, (P l : ℤ) * ((deg l.1 : ℤ) - 2) = -∑ l, (P l : ℤ) * (2 - (deg l.1 : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this]
    linarith
  intro l
  show P l ≤ B
  have hle := Finset.single_le_sum (fun l _ => hnn l) (Finset.mem_univ l)
  rw [htot] at hle
  have := hterm l
  have hB : (B : ℤ) = |w| + Fintype.card {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} + 1 := by
    simp [B]
  have habs := neg_abs_le w
  have : (P l : ℤ) ≤ B := by
    rw [hB]
    linarith
  exact_mod_cast this

include hunit in
/-- The Poincaré pairing of two complexified basis vectors vanishes unless their degrees add up
to the real dimension. -/
theorem quantumPoincareBasis_pairing_eq_zero (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (i j : Fin (L + 1)) (hij : deg i + deg j ≠ 2 * TopologicalSpace.dim Y.over.left) :
    (quantumPoincareBasis Y φ).2.2 ((quantumPoincareBasis Y φ).1 i)
      ((quantumPoincareBasis Y φ).1 j) = 0 := by
  obtain ⟨h1, h2, _⟩ :=
    structureConstantSpecializationLeaf1_insertion_and_unit Y L φ deg hφ hunit
  beta_reduce at h2
  obtain ⟨a, ha⟩ := h2 i
  obtain ⟨b, hb⟩ := h2 j
  have hTauOf : ∀ (r : ℕ) (a : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) r),
      complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
          (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) r a) =
        DirectSum.of (fun n => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) r
          ((complexBettiCompare (TopCat.of (ComplexPoint Y.over)) r).symm a) := by
    intro r a
    show DirectSum.congrLinearEquiv
        (fun s => (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) s).symm)
        (DirectSum.of _ r a) = _
    rw [DirectSum.coe_congrLinearEquiv]
    exact DirectSum.lmap_lof _ _ _
  have hTauSymmOf : ∀ (r : ℕ) (z : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm
        (DirectSum.of _ r z) =
      DirectSum.of _ r ((complexBettiCompare (TopCat.of (ComplexPoint Y.over)) r) z) := by
    intro r z
    apply (complexBettiToTauCeti _).injective
    rw [LinearEquiv.apply_symm_apply, hTauOf]
    simp
  have hint0 : ∀ (n : ℕ) (z : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n),
      n ≠ 2 * TopologicalSpace.dim Y.over.left →
      integration (TopologicalSpace.dim Y.over.left) Y.over (DirectSum.of _ n z) = 0 := by
    intro n z hn
    have hint : ∀ v, integration (TopologicalSpace.dim Y.over.left) Y.over v =
        Singular.cohomologyEquivDualHomology ℂ (TopCat.of (ComplexPoint Y.over))
          (2 * TopologicalSpace.dim Y.over.left) (v (2 * TopologicalSpace.dim Y.over.left))
          (integralToComplexHomology (ComplexPoint Y.over)
            (2 * TopologicalSpace.dim Y.over.left)
            (Classical.choose (ExistsUnique.exists
              (integral_complex_fundamental_class (TopologicalSpace.dim Y.over.left) Y.over)))) :=
      fun v => rfl
    rw [hint, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn)]
    simp
  rw [quantumPoincareBasis_snd, canonicalPoincarePairing_apply, ha, hb,
    (singularCohomologyCupAlgebra (TopCat.of (ComplexPoint Y.over)) ℂ).1, hTauSymmOf]
  exact hint0 _ _ hij

include hφ hunit in
/-- The Poincaré form on the complexified basis vanishes on classes of different parity. -/
theorem quantumPoincareBasis_parity (i j : Fin (L + 1)) (hij : ((deg i : ℤ) : ZMod 2) + ((deg j : ℤ) : ZMod 2) ≠ 0) :
    (quantumPoincareBasis Y φ).2.2 ((quantumPoincareBasis Y φ).1 i)
      ((quantumPoincareBasis Y φ).1 j) = 0 := by
  refine quantumPoincareBasis_pairing_eq_zero Y φ deg hunit hφ i j fun h => hij ?_
  have h2 : ((2 * TopologicalSpace.dim Y.over.left : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_mul]
    exact zero_mul _
  rw [← h2, ← h]
  push_cast
  rfl

/-- The Poincaré form is nondegenerate and the second basis is left dual to the first. -/
theorem quantumPoincareBasis_nondegenerate_dual :
    (quantumPoincareBasis Y φ).2.2.Nondegenerate ∧
      ∀ i j, (quantumPoincareBasis Y φ).2.2 ((quantumPoincareBasis Y φ).2.1 i)
        ((quantumPoincareBasis Y φ).1 j) = if j = i then 1 else 0 := by
  rw [quantumPoincareBasis_snd, quantumPoincareBasis_dual]
  generalize (quantumPoincareBasis Y φ).1 = e
  generalize (canonicalPoincarePairing Y) = B
  exact ⟨B.2, fun i j => LinearMap.BilinForm.apply_dualBasis_left B.2 e i j⟩

end HodgeAtoms
