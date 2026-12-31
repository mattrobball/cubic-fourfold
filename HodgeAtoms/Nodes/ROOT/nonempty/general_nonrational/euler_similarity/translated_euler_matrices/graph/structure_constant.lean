module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.restricted_series_weighted
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.structure_constant_specialization.leaf1.even_profile_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_unit_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeConjecture.Lemmas.LinearAlgebra.HodgeStructure
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.constant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.exp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.monomial_finset
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.variable_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.restricted_unit_vanishing

public section

open scoped MvPowerSeries.WithPiTopology BigOperators DirectSum TensorProduct Classical

namespace HodgeAtoms

private def sucFin {s m : ℕ} (hms : m ≤ s) (j : Fin m) : Fin (s + 1) :=
  ⟨j.val + 1, Nat.succ_lt_succ (j.isLt.trans_le hms)⟩

@[simp] private theorem sucFin_val {s m : ℕ} (hms : m ≤ s) (j : Fin m) :
    (sucFin hms j).val = j.val + 1 := rfl

private noncomputable def translatedEulerProfileOf {L s m : ℕ} (ret : Fin (s + 1) ↪ Fin (L + 1))
    (eQ : Fin (L + 1) → ℕ)
    (J : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) :
    ({l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} → ℕ) :=
  fun l => if h : ∃ i : {i : Fin (s + 1) // m < i.val}, l.1 = ret i.val
    then J (some h.choose) else 0

private noncomputable def translatedEulerImg {σ MY : Type} [AddCommMonoid MY] (energy : MY →+ ℝ)
    {L s m : ℕ} (ret : Fin (s + 1) ↪ Fin (L + 1)) (eQ : Fin (L + 1) → ℕ)
    (tt : Fin (s + 1) → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)) :
    ({l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2}) →
      MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) :=
  fun l => if h : ∃ i : {i : Fin (s + 1) // m < i.val}, l.1 = ret i.val
    then tt h.choose.val else 0

private noncomputable def translatedEulerCoeffB {MY : Type} [AddCommMonoid MY]
    (energy : MY →+ ℝ) :=
  (@algebraMap (LaurentSeries ℂ) (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) _
    TauCeti.NovikovSeries.instSemiring TauCeti.NovikovSeries.instAlgebra).comp
    (algebraMap ℂ (LaurentSeries ℂ))

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

private theorem translatedEulerEvalCoeff_sum
    (W : SmoothProjectiveComplexVariety)
    (AW : TauCeti.AlgebraicGeometry.InvertibleSheaf W.scheme)
    (hAW : IsAmple W.scheme AW) (s m : ℕ) (hms : m ≤ s)
    (deg : Fin (s + 1) → ℕ)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces W).1.1)
    (L : ℕ)
    (φQ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint W.over)) n))
    (i j k : Fin (L + 1))
    {MY : Type} [AddCommMonoid MY] (energy : MY →+ ℝ) {σ : Type}
    (tt : Fin (s + 1) → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (δ : ↥(effectiveNumericalCurveClasses W.structureMap))
    (f : let d := TopologicalSpace.dim W.scheme
        letI : IsProper (W.over.left ↘ Spec (.of ℂ)) := by
          change IsProper W.structureMap
          exact IsProjective.isProper (f := W.structureMap)
        letI : SmoothOfRelativeDimension d (W.over.left ↘ Spec (.of ℂ)) := by
          change SmoothOfRelativeDimension d W.structureMap
          infer_instance
        (coefficientRings (F := ℂ) W.over.left d AW hAW ℂ m s hms
          (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1)).finiteHomogeneous)
    (hf : f.val = restrictedCorrelatorSeries W AW hAW s m φ
      ((quantumPoincareBasis W φQ).1 i) ((quantumPoincareBasis W φQ).1 j)
      ((quantumPoincareBasis W φQ).1 k))
    (p : ↥(effectiveNumericalCurveClasses W.structureMap) →
      MvPolynomial (Option {i : Fin (s + 1) // m < i.val}) ℂ)
    (hp : ∀ δ : ↥(effectiveNumericalCurveClasses W.structureMap),
      (↑(p δ) : MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ) = f.1.coeff δ) :
    MvPolynomial.eval₂ (MvPowerSeries.C.comp (translatedEulerCoeffB energy))
        (tt ∘ (fun i : Option {i : Fin (s + 1) // m < i.val} => Option.elim' 0 Subtype.val i))
        (p δ) =
      ∑ J ∈ (p δ).support.filter (fun J => J none = 0),
        MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
            ((p δ).coeff J)) *
          ∏ u : {i : Fin (s + 1) // m < i.val}, tt u.1 ^ J (some u) := by
    rw [MvPolynomial.eval₂_eq']
    have hvanish : ∑ J ∈ (p δ).support.filter (fun J => ¬ J none = 0),
        (MvPowerSeries.C.comp (translatedEulerCoeffB energy))
            ((p δ).coeff J) *
          ∏ u, (tt ∘
            (fun i : Option {i : Fin (s + 1) // m < i.val} =>
              Option.elim' 0 Subtype.val i)) u ^ J u = 0 := by
      apply Finset.sum_eq_zero
      intro J hJ
      have hJn : ¬ J none = 0 := (Finset.mem_filter.mp hJ).2
      have hcoeff0 : (p δ).coeff J = 0 := by
        have hf1' : f.1.coeff δ = (restrictedCorrelatorSeries W AW hAW s m φ
            ((quantumPoincareBasis W φQ).1 i) ((quantumPoincareBasis W φQ).1 j)
            ((quantumPoincareBasis W φQ).1 k)).coeff δ :=
          congrArg (fun g => g.coeff δ) hf
        have h4 : MvPowerSeries.coeff J (↑(p δ) :
            MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ) =
            restrictedProductCoefficient W s m
              (fun j => complexBettiToTauCeti _ (restrictedBulkInsertion W s φ j)) δ
              (complexBettiToTauCeti _ ((quantumPoincareBasis W φQ).1 i))
              (complexBettiToTauCeti _ ((quantumPoincareBasis W φQ).1 j))
              (complexBettiToTauCeti _ ((quantumPoincareBasis W φQ).1 k)) J := by
          rw [hp δ, hf1']
          exact restrictedCorrelatorSeries_coeff W AW hAW s m φ _ _ _ δ J
        rw [show (p δ).coeff J =
            MvPowerSeries.coeff J (↑(p δ) :
              MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ) from by
          rw [MvPolynomial.coeff_coe], h4]
        exact restrictedProductCoefficient_unit_vanishing W s m
          (fun j => complexBettiToTauCeti _ (restrictedBulkInsertion W s φ j)) δ
          (complexBettiToTauCeti _ ((quantumPoincareBasis W φQ).1 i))
          (complexBettiToTauCeti _ ((quantumPoincareBasis W φQ).1 j))
          (complexBettiToTauCeti _ ((quantumPoincareBasis W φQ).1 k)) J
          (Nat.pos_of_ne_zero hJn)
      rw [hcoeff0, map_zero]
      try ring
    have key : (∑ x ∈ (p δ).support.filter (fun J => J none = 0),
          (MvPowerSeries.C.comp (translatedEulerCoeffB energy)) ((p δ).coeff x) *
            ∏ u, (tt ∘ fun i => Option.elim' 0 Subtype.val i) u ^ x u) +
        (∑ J ∈ (p δ).support.filter (fun J => ¬ J none = 0),
          (MvPowerSeries.C.comp (translatedEulerCoeffB energy)) ((p δ).coeff J) *
            ∏ u, (tt ∘ fun i => Option.elim' 0 Subtype.val i) u ^ J u) =
      ∑ x ∈ (p δ).support.filter (fun J => J none = 0),
          (MvPowerSeries.C.comp (translatedEulerCoeffB energy)) ((p δ).coeff x) *
            ∏ u, (tt ∘ fun i => Option.elim' 0 Subtype.val i) u ^ x u :=
      (congrArg (fun t =>
          (∑ x ∈ (p δ).support.filter (fun J => J none = 0),
            (MvPowerSeries.C.comp (translatedEulerCoeffB energy)) ((p δ).coeff x) *
              ∏ u, (tt ∘ fun i => Option.elim' 0 Subtype.val i) u ^ x u) + t)
        hvanish).trans (add_zero (∑ x ∈ (p δ).support.filter (fun J => J none = 0),
          (MvPowerSeries.C.comp (translatedEulerCoeffB energy)) ((p δ).coeff x) *
            ∏ u, (tt ∘ fun i => Option.elim' 0 Subtype.val i) u ^ x u))
    rw [← Finset.sum_filter_add_sum_filter_not (p δ).support (fun J => J none = 0), key]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJ0e := (Finset.mem_filter.mp hJ).2
    have hprod : ∏ u : Option {i : Fin (s + 1) // m < i.val},
          (tt ∘ (fun i : Option {i : Fin (s + 1) // m < i.val} =>
            Option.elim' 0 Subtype.val i)) u ^ J u =
        ∏ i : {i : Fin (s + 1) // m < i.val}, tt i.1 ^ J (some i) := by
      rw [Fintype.prod_option,
        show (tt ∘ (fun i : Option {i : Fin (s + 1) // m < i.val} =>
          Option.elim' 0 Subtype.val i)) none = tt 0 from rfl,
        hJ0e, pow_zero, one_mul]
      rfl
    simp only [RingHom.comp_apply]
    rw [hprod]

private theorem translatedEulerProd_eq_prod
    {MY : Type} [AddCommMonoid MY] (energy : MY →+ ℝ) {σ : Type}
    {L s : ℕ} {m : ℕ} (ret : Fin (s + 1) ↪ Fin (L + 1)) (eQ : Fin (L + 1) → ℕ)
    (tt : Fin (s + 1) → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (hret_ne_zero : ∀ a : Fin (s + 1), a ≠ 0 → ret a ≠ 0)
    (hne2_bulk : ∀ a : Fin (s + 1), m < a.val → (eQ (ret a) : ℤ) ≠ 2)
    (J : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) :
    (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^
        translatedEulerProfileOf ret eQ J l)
      (Finset.univ.sort (· ≤ ·))).prod =
        ∏ u : {i : Fin (s + 1) // m < i.val}, tt u.1 ^ J (some u) := by
    have hfac : (fun l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} =>
          (translatedEulerImg energy (m := m) ret eQ tt l) ^
            translatedEulerProfileOf ret eQ J l) =
        fun l => if h : ∃ u : {i : Fin (s + 1) // m < i.val}, l.1 = ret u.1
          then tt h.choose.val ^ J (some h.choose) else 1 := by
      funext l
      show translatedEulerImg energy (m := m) ret eQ tt l ^ translatedEulerProfileOf ret eQ J l =
        if h : ∃ u : {i : Fin (s + 1) // m < i.val}, l.1 = ret u.1
          then tt h.choose.val ^ J (some h.choose) else 1
      by_cases h0 : ∃ u : {i : Fin (s + 1) // m < i.val}, l.1 = ret u.1
      · have h1 : translatedEulerImg energy (m := m) ret eQ tt l =
            (if h : ∃ i : {i : Fin (s + 1) // m < i.val}, l.1 = ret i.val
              then tt h.choose.val else 0) := rfl
        have h2 : translatedEulerProfileOf ret eQ J l =
            (if h : ∃ i : {i : Fin (s + 1) // m < i.val}, l.1 = ret i.val
              then J (some h.choose) else 0) := rfl
        rw [h1, h2]
        repeat rw [dif_pos h0]
      · have h1 : translatedEulerImg energy (m := m) ret eQ tt l =
            (if h : ∃ i : {i : Fin (s + 1) // m < i.val}, l.1 = ret i.val
              then tt h.choose.val else 0) := rfl
        have h2 : translatedEulerProfileOf ret eQ J l =
            (if h : ∃ i : {i : Fin (s + 1) // m < i.val}, l.1 = ret i.val
              then J (some h.choose) else 0) := rfl
        rw [h1, h2]
        repeat rw [dif_neg h0]
        rw [pow_zero]
    rw [← List.prod_toFinset
        (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^
          translatedEulerProfileOf ret eQ J l)
        (Finset.sort_nodup Finset.univ (· ≤ ·)),
      Finset.sort_toFinset, hfac]
    have hsub2 : Finset.univ.filter
        (fun l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} =>
          ∃ u : {i : Fin (s + 1) // m < i.val}, l.1 = ret u.1) ⊆
        (Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2}) :=
      Finset.filter_subset _ _
    have hzero2 : ∀ l ∈ (Finset.univ :
          Finset {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2}),
        l ∉ Finset.univ.filter
          (fun l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} =>
            ∃ u : {i : Fin (s + 1) // m < i.val}, l.1 = ret u.1) →
        (if h : ∃ u : {i : Fin (s + 1) // m < i.val}, l.1 = ret u.1
          then tt h.choose.val ^ J (some h.choose) else 1) = 1 := by
      intro l _ hl
      have h1 : ¬∃ u : {i : Fin (s + 1) // m < i.val}, l.1 = ret u.1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact hl
      rw [dif_neg h1]
    rw [← Finset.prod_subset hsub2 hzero2]
    have hfilter : Finset.univ.filter
        (fun l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} =>
          ∃ u : {i : Fin (s + 1) // m < i.val}, l.1 = ret u.1) =
        Finset.univ.image
          (fun u : {i : Fin (s + 1) // m < i.val} =>
            (⟨ret u.1, hret_ne_zero u.1 (fun h0 => by have h2 := u.2; rw [h0] at h2; exact Nat.not_lt_zero m h2),
              hne2_bulk u.1 u.2⟩ :
              {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2})) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨u, Subtype.ext hu.symm⟩
      · rintro ⟨u, hu⟩
        exact ⟨u, by rw [← hu]⟩
    rw [hfilter]
    rw [Finset.prod_image (f := fun l => if h : ∃ u : {i : Fin (s + 1) // m < i.val},
        l.1 = ret u.1 then tt h.choose.val ^ J (some h.choose) else 1)
      (g := fun u : {i : Fin (s + 1) // m < i.val} =>
        (⟨ret u.1, hret_ne_zero u.1 (fun h0 => by have h2 := u.2; rw [h0] at h2; exact Nat.not_lt_zero m h2),
          hne2_bulk u.1 u.2⟩ :
          {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2}))
      (fun a _ b _ h => by
        have hv := congrArg Subtype.val h
        exact Subtype.ext (ret.injective hv))]
    refine Finset.prod_congr rfl fun u _ => ?_
    have h0 : ∃ v : {i : Fin (s + 1) // m < i.val},
        (⟨ret u.1, hret_ne_zero u.1 (fun h0 => by have h2 := u.2; rw [h0] at h2; exact Nat.not_lt_zero m h2),
          hne2_bulk u.1 u.2⟩ :
          {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2}).1 = ret v.1 := ⟨u, rfl⟩
    rw [dif_pos h0]
    have hspec := h0.choose_spec
    have hval : h0.choose.1 = u.1 := ret.injective hspec.symm
    rw [show h0.choose = u from Subtype.ext hval]
set_option cleanup.letToHave false in
/-- Step B5 of the translated Euler matrix plan: for one smooth projective variety, every
structure constant of the restricted quantum product is paired, in a coordinatewise-closed
Novikov graph subalgebra `G`, with its image under a translated coefficient map. One smooth
projective variety only; the blowup and the centers enter in later steps. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.structure_constant"]
theorem novikovGraph_structureConstant
    (W : SmoothProjectiveComplexVariety)
    (AW : TauCeti.AlgebraicGeometry.InvertibleSheaf W.scheme)
    (hAW : IsAmple W.scheme AW) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces W).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree W p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients W.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of W.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of W.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (φQ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint W.over)) n))
    (eQ : Fin (L + 1) → ℕ)
    (hQ : ∀ i, ∃ a, φQ i = DirectSum.of _ (eQ i) a)
    (hunitQ : φQ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint W.over))))
    (ret : Fin (s + 1) ↪ Fin (L + 1))
    (hret0 : ret 0 = 0)
    (hretDeg : ∀ i, eQ (ret i) = deg i)
    (hretPhi : ∀ i, (quantumPoincareBasis W φQ).1 (ret i) =
      complexPointULiftToBetti W.over (φ i).val)
    {A : Type} [Ring A] [Algebra ℂ A]
    (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal A)
    (parityPieces : ZMod 2 → Submodule ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n))
    (parityDecomposition : DirectSum.Decomposition parityPieces)
    (pairingExtension : ((A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n)) →+
      (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n)) →+ A))
    (pair : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2} →
      Multiplicative (effectiveNumericalCurveClasses W.over.hom) → ℂ)
    (cY : Multiplicative (effectiveNumericalCurveClasses W.over.hom) → A)
    (red : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) →
      Multiplicative (effectiveNumericalCurveClasses W.over.hom) →
      ({l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} → ℕ) → ℂ)
    (u : Fin (L + 1) → A)
    (h : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2} → ℂ)
    (v : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2} → A)
    (u' : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} → A)
    (expV : Multiplicative (effectiveNumericalCurveClasses W.over.hom) → A)
    (cEval : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → A)
    (star : (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n)) →+
      (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n)) →+
      (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n)))
    (hfil : letI : DirectSum.Decomposition parityPieces := parityDecomposition
      letI : FiniteDimensional ℂ
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n) :=
        Module.Finite.of_basis (quantumPoincareBasis W φQ).1
      filteredActualQuantumCoefficientSubstitution grading 𝒜 parityPieces F
        (quantumPoincareBasis W φQ).1 0 (fun j => (eQ j : ℤ))
        (quantumPoincareBasis W φQ).2.2 (quantumPoincareBasis W φQ).2.1
        pairingExtension pair cY red u h v u' expV cEval star)
    (pairing : Fin m → ↥(effectiveNumericalCurveClasses W.structureMap) →+ ℂ)
    (hpair : ∀ (l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2}) (j : Fin m)
        (c : Multiplicative (effectiveNumericalCurveClasses W.over.hom)),
        l.1 = ret ⟨j.val + 1, Nat.succ_lt_succ (j.isLt.trans_le hms)⟩ →
          pair l c = pairing j (Multiplicative.toAdd c))
    (hred : ∀ (i j k : Fin (L + 1)) (c : Multiplicative (effectiveNumericalCurveClasses W.over.hom))
        (P : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} → ℕ),
        red i j k c P =
          if ∀ t : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2},
              ((eQ t.1 : ℕ) : ZMod 2) = 1 → P t ≤ 1 then
            bulkCorrelatorCoefficient W φQ eQ hQ i j k (Multiplicative.toAdd c)
              (fun t => if ht : t ≠ 0 ∧ (eQ t : ℤ) ≠ 2 then P ⟨t, ht⟩ else 0)
          else 0)
    {MY : Type} [AddCommMonoid MY] (energy : MY →+ ℝ)
    (hpos : ∀ β : MY, β ≠ 0 → 0 < energy β)
    {σ : Type}
    (G : Subalgebra ℂ
      (A × MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)))
    (hK : ∀ (I : σ →₀ ℕ) (β : MY), ∃ m₀ : ℕ, ∀ x s, (x, s) ∈ G → x ∈ F m₀ →
        (MvPowerSeries.coeff I s).coeff β = 0)
    (hL : ∀ x s, (∀ (m : ℕ) (I : σ →₀ ℕ) (β : MY), ∃ x' s', (x', s') ∈ G ∧ x - x' ∈ F m ∧
        (MvPowerSeries.coeff I s').coeff β = (MvPowerSeries.coeff I s).coeff β) →
      (x, s) ∈ G)
    (push : ↥(effectiveNumericalCurveClasses W.structureMap) →+ MY)
    (exponent : ↥(effectiveNumericalCurveClasses W.structureMap) →+ ℤ)
    (cy : Fin m → ℂ)
    (tt : Fin (s + 1) → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (ψ : let d := TopologicalSpace.dim W.scheme
      letI : IsProper (W.over.left ↘ Spec (.of ℂ)) := by
        change IsProper W.structureMap
        exact IsProjective.isProper (f := W.structureMap)
      letI : SmoothOfRelativeDimension d (W.over.left ↘ Spec (.of ℂ)) := by
        change SmoothOfRelativeDimension d W.structureMap
        infer_instance
      (coefficientRings (F := ℂ) W.over.left d AW hAW ℂ m s hms
        (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1)).finiteHomogeneous
      →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (hCoeff : let d := TopologicalSpace.dim W.scheme
      letI : IsProper (W.over.left ↘ Spec (.of ℂ)) := by
        change IsProper W.structureMap
        exact IsProjective.isProper (f := W.structureMap)
      letI : SmoothOfRelativeDimension d (W.over.left ↘ Spec (.of ℂ)) := by
        change SmoothOfRelativeDimension d W.structureMap
        infer_instance
      IsTranslatedEulerCoefficientMap (energyOnEffectiveNumericalClasses W.structureMap AW) energy
        (coefficientRings (F := ℂ) W.over.left d AW hAW ℂ m s hms
          (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1)).finiteHomogeneous
        push exponent pairing (tt ∘ (fun i : Option {i : Fin (s + 1) // m < i.val} => Option.elim' 0 Subtype.val i)) (tt ∘ (fun j : Fin m => ⟨j.val + 1, Nat.succ_lt_succ (j.isLt.trans_le hms)⟩)) cy ψ)
    (hu1 : ∀ i : Fin (s + 1), (u (ret i), tt i) ∈ G)
    (hu2 : ∀ l : Fin (L + 1), l ∉ Set.range ret → (u l, 0) ∈ G)
    (hq : ∀ δ : ↥(effectiveNumericalCurveClasses W.structureMap),
        (cY (Multiplicative.ofAdd δ),
          MvPowerSeries.C (TauCeti.NovikovSeries.single (push δ)
            (HahnSeries.single (exponent δ) 1))) ∈ G) :
    ∀ (i j k : Fin (L + 1)) (f : let d := TopologicalSpace.dim W.scheme
        letI : IsProper (W.over.left ↘ Spec (.of ℂ)) := by
          change IsProper W.structureMap
          exact IsProjective.isProper (f := W.structureMap)
        letI : SmoothOfRelativeDimension d (W.over.left ↘ Spec (.of ℂ)) := by
          change SmoothOfRelativeDimension d W.structureMap
          infer_instance
        (coefficientRings (F := ℂ) W.over.left d AW hAW ℂ m s hms
          (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1)).finiteHomogeneous),
      f.val = restrictedCorrelatorSeries W AW hAW s m φ
        ((quantumPoincareBasis W φQ).1 i) ((quantumPoincareBasis W φQ).1 j)
        ((quantumPoincareBasis W φQ).1 k) →
      (cEval i j k, ψ f) ∈ G := by
  classical
  intro i j k f hf
  let _ : CommRing (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) :=
    (inferInstance : CommRing (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
  let _ : CommRing (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)) :=
    (inferInstance : CommRing (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)))
  let _ : Algebra ℂ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) :=
    (inferInstance : Algebra ℂ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
  let _ : Algebra ℂ (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)) :=
    (inferInstance : Algebra ℂ (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)))
  have hret_ne_zero : ∀ a : Fin (s + 1), a ≠ 0 → ret a ≠ 0 := by
    intro a ha h
    apply ha
    apply ret.injective
    rw [h, hret0]
  have hdivIdx_ne : ∀ j : Fin m,
      ((sucFin hms j) : Fin (s + 1)) ≠ 0 := by
    intro j h
    have hv := congrArg Fin.val h
    simp at hv
  have hz2 : ∀ j : Fin m,
      (eQ (ret (sucFin hms j)) : ℤ) = 2 := by
    intro j
    have h1 := hretDeg (sucFin hms j)
    have h2 := hdeg2 (sucFin hms j)
      (Nat.succ_le_of_lt (Nat.zero_lt_succ _)) (Nat.succ_le_of_lt j.isLt)
    exact_mod_cast (h1.trans h2)
  have hne2_bulk : ∀ a : Fin (s + 1), m < a.val → (eQ (ret a) : ℤ) ≠ 2 := by
    intro a ha
    obtain ⟨k, hk2, hki⟩ := hdeg a ha
    have h1 := hretDeg a
    have h3 : (eQ (ret a) : ℤ) = 2 * (k : ℤ) := by exact_mod_cast (h1.trans hki)
    omega
  let efun : Fin m → {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2} :=
    fun j => ⟨ret (sucFin hms j),
      hret_ne_zero _ (hdivIdx_ne j), hz2 j⟩
  have hinj : Function.Injective efun := by
    intro j₁ j₂ he
    have h1 : ret ⟨j₁.val + 1, Nat.succ_lt_succ (j₁.isLt.trans_le hms)⟩ =
        ret ⟨j₂.val + 1, Nat.succ_lt_succ (j₂.isLt.trans_le hms)⟩ := congrArg Subtype.val he
    have h2 := ret.injective h1
    have h3 : j₁.val + 1 = j₂.val + 1 := congrArg Fin.val h2
    exact Fin.ext (by omega)
  have reindex : ∀ (g : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2} → ℂ),
      (∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2}, (∀ j : Fin m, l ≠ efun j) → g l = 0) →
      ∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2}, g l = ∑ j : Fin m, g (efun j) := by
    intro g hg
    have hcomp : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
        l ∉ Finset.image efun Finset.univ → g l = 0 := by
      intro l hl
      apply hg l
      intro j heq
      apply hl
      rw [heq]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hsplit : ∑ l, g l =
        ∑ l ∈ Finset.univ.filter (· ∈ Finset.image efun Finset.univ), g l +
          ∑ l ∈ Finset.univ.filter (· ∉ Finset.image efun Finset.univ), g l :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have h2 : ∑ l ∈ Finset.univ.filter (· ∉ Finset.image efun Finset.univ), g l = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      exact hcomp l (Finset.mem_filter.mp hl).2
    have h3 : Finset.univ.filter (· ∈ Finset.image efun Finset.univ) =
        Finset.image efun Finset.univ := by
      ext l
      simp [Finset.mem_image]
    rw [h2, h3, Finset.sum_image (fun a _ b _ h => hinj h), add_zero]
  -- Unpack the filtered substitution predicate into its second-level conjuncts.
  letI := parityDecomposition
  haveI : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) n) :=
    Module.Finite.of_basis (quantumPoincareBasis W φQ).1
  have hfil' : filteredActualQuantumCoefficientSubstitution grading 𝒜 parityPieces F
      (quantumPoincareBasis W φQ).1 0 (fun j => (eQ j : ℤ))
      (quantumPoincareBasis W φQ).2.2 (quantumPoincareBasis W φQ).2.1
      pairingExtension pair cY red u h v u' expV cEval star := hfil
  obtain ⟨-, -, hZeroSep, -, -, -, -, -, -, -, -, -, -, hu_deg2, hu_degne, hvnil, -, hexpv, -,
    hfinPred, hcapprox, -, -, -, -⟩ :=
    unfolding hfil'
  clear hfil
  have hu_deg2' : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
      u l.1 = algebraMap ℂ A (h l) + v l := fun l => (hu_deg2 l).1
  have hu_degne' : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2},
      u l.1 = u' l := fun l => (hu_degne l).1
  -- h at the retained degree-two labels is the translated divisor constant `cy j`.
  have hdiv : ∀ j : Fin m, h (efun j) = cy j := by
    intro j
    have hs : (algebraMap ℂ A (h (efun j)) + v (efun j), tt ⟨j.val + 1,
        Nat.succ_lt_succ (j.isLt.trans_le hms)⟩) ∈ G := by
      have h1 := hu1 (sucFin hms j)
      rw [← hu_deg2' (efun j)]
      exact h1
    have hc : (MvPowerSeries.constantCoeff (tt ⟨j.val + 1,
        Nat.succ_lt_succ (j.isLt.trans_le hms)⟩)).coeff 0 = algebraMap ℂ (LaurentSeries ℂ) (cy j) :=
      hCoeff.divisorAtOrigin j
    exact novikovGraph_constant F energy hpos G hK (v (efun j)) (tt ⟨j.val + 1,
        Nat.succ_lt_succ (j.isLt.trans_le hms)⟩) (h (efun j)) (cy j) (hvnil (efun j)) hs hc
  -- h vanishes off the retained labels.
  have hoff : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
      (∀ j : Fin m, l ≠ efun j) → h l = 0 := by
    intro l hl
    have hnotret : l.1 ∉ Set.range ret := by
      rintro ⟨a, ha⟩
      have ha0 : a ≠ 0 := by
        intro h
        apply l.2.1
        rw [← ha, h, hret0]
      have h2 : deg a = 2 := by
        have h3 := l.2.2
        rw [← ha, hretDeg] at h3
        exact_mod_cast h3
      have ha_le : a.val ≤ m := by
        by_contra hgt
        obtain ⟨k, hk2, hki⟩ := hdeg a (Nat.lt_of_not_le hgt)
        omega
      have ha_ge : 1 ≤ a.val := Nat.pos_of_ne_zero (fun h0 => ha0 (Fin.ext h0))
      exact hl ⟨a.val - 1, by omega⟩ (by
        apply Subtype.ext
        show l.1 = ret ⟨a.val - 1 + 1, _⟩
        rw [← ha]
        congr 1
        exact Fin.ext (by simp; omega))
    have hs : (algebraMap ℂ A (h l) + v l, (0 : MvPowerSeries σ
        (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))) ∈ G := by
      have h1 := hu2 l.1 hnotret
      rw [← hu_deg2' l]
      exact h1
    have hc : (MvPowerSeries.constantCoeff (0 : MvPowerSeries σ
        (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))).coeff 0 =
        algebraMap ℂ (LaurentSeries ℂ) 0 := by simp
    exact novikovGraph_constant F energy hpos G hK (v l) (0 : MvPowerSeries σ
      (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)) (h l) 0 (hvnil l) hs hc
  have hsum : ∀ c : Multiplicative (effectiveNumericalCurveClasses W.over.hom),
      ∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2}, pair l c * h l =
        ∑ j : Fin m, cy j * pairing j (Multiplicative.toAdd c) := by
    intro c
    have h1 := reindex (fun l => pair l c * h l) (fun l hl => by simp [hoff l hl])
    rw [h1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hdiv j, hpair (efun j) j c rfl, mul_comm]
  -- The filtered exponential partners and the monomial partners.
  have hCB : ∀ x : ℂ, MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy x) =
      algebraMap ℂ (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)) x := by
    intro x
    have h1 : (translatedEulerCoeffB energy) x =
        (@algebraMap (LaurentSeries ℂ)
          (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) _
          TauCeti.NovikovSeries.instSemiring TauCeti.NovikovSeries.instAlgebra).comp
          (algebraMap ℂ (LaurentSeries ℂ)) x := rfl
    rw [h1, RingHom.comp_apply, MvPowerSeries.algebraMap_apply,
      TauCeti.NovikovSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      TauCeti.NovikovSeries.algebraMap_apply]
  have smul_CB : ∀ (q x : ℂ), q • (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy x) :
      MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)) =
      MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (q * x)) := by
    intro q x
    rw [Algebra.smul_def, ← hCB, ← map_mul, ← map_mul]
  have hexpv_all : ∀ δ : ↥(effectiveNumericalCurveClasses W.structureMap),
      (expV (Multiplicative.ofAdd δ),
        NormedSpace.exp ((∑ j : Fin m, tt (sucFin hms j) *
          MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (pairing j δ))) -
          MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
            (∑ j : Fin m, cy j * pairing j δ)))) ∈ G := by
    intro δ
    have hcδ : ∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
        pair l (Multiplicative.ofAdd δ) * h l = ∑ j : Fin m, cy j * pairing j δ := hsum _
    have hreta : ∀ j : Fin m,
        pair (efun j) (Multiplicative.ofAdd δ) = pairing j δ := fun j => by
      rw [hpair (efun j) j (Multiplicative.ofAdd δ) rfl, toAdd_ofAdd]
    have himg_sum : (∑ j : Fin m, pairing j δ • (algebraMap ℂ A (h (efun j)) + v (efun j)),
        ∑ j : Fin m, pairing j δ • tt (sucFin hms j)) ∈ G := by
      have himg_mem : ∀ j : Fin m,
          (pairing j δ • (algebraMap ℂ A (h (efun j)) + v (efun j)),
           pairing j δ • tt (sucFin hms j)) ∈ G := by
        intro j
        have h2 := hu_deg2' (efun j)
        have h1 := hu1 (sucFin hms j)
        rw [← h2]
        exact G.smul_mem h1 (pairing j δ)
      have hzip : ∀ T : Finset (Fin m),
          (∑ j ∈ T, pairing j δ • (algebraMap ℂ A (h (efun j)) + v (efun j)),
           ∑ j ∈ T, pairing j δ • tt (sucFin hms j)) =
          ∑ j ∈ T, (pairing j δ • (algebraMap ℂ A (h (efun j)) + v (efun j)),
                    pairing j δ • tt (sucFin hms j)) := by
        intro T
        induction T using Finset.induction_on with
        | empty => rfl
        | insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          rfl
      rw [hzip]
      exact G.sum_mem fun j _ => himg_mem j
    have hcompl : ∑ l ∈ Finset.univ.filter (· ∉ Finset.image efun Finset.univ),
        pair l (Multiplicative.ofAdd δ) * h l = 0 := by
      have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ
        (· ∈ Finset.image efun Finset.univ) (fun l => pair l (Multiplicative.ofAdd δ) * h l)
      rw [hcδ] at hadd
      have himg2 : ∑ l ∈ Finset.univ.filter (· ∈ Finset.image efun Finset.univ),
          pair l (Multiplicative.ofAdd δ) * h l = ∑ j : Fin m, pairing j δ * cy j := by
        rw [show Finset.univ.filter (· ∈ Finset.image efun Finset.univ) =
            Finset.image efun Finset.univ by ext l; simp [Finset.mem_image]]
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hreta j, hdiv j]
      rw [himg2] at hadd
      have hcyc : ∑ j : Fin m, pairing j δ * cy j = ∑ j : Fin m, cy j * pairing j δ :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcyc] at hadd
      linear_combination hadd
    have hout_sum : (∑ l ∈ Finset.univ.filter (· ∉ Finset.image efun Finset.univ),
        (pair l (Multiplicative.ofAdd δ)) • v l, 0) ∈ G := by
      have hout_mem : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
          l ∈ Finset.univ.filter (· ∉ Finset.image efun Finset.univ) →
          (pair l (Multiplicative.ofAdd δ) • v l,
           -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
             (pair l (Multiplicative.ofAdd δ) * h l))) ∈ G := by
        intro l hl
        have hl' : l ∉ Finset.image efun Finset.univ := (Finset.mem_filter.mp hl).2
        have hnotret : l.1 ∉ Set.range ret := by
          rintro ⟨a, ha⟩
          have ha0 : a ≠ 0 := by
            intro h
            apply l.2.1
            rw [← ha, h, hret0]
          have h2 : deg a = 2 := by
            have h3 := l.2.2
            rw [← ha, hretDeg] at h3
            exact_mod_cast h3
          have ha_le : a.val ≤ m := by
            by_contra hgt
            obtain ⟨k, hk2, hki⟩ := hdeg a (Nat.lt_of_not_le hgt)
            omega
          have ha_ge : 1 ≤ a.val := Nat.pos_of_ne_zero (fun h0 => ha0 (Fin.ext h0))
          exact hl' (Finset.mem_image.mpr ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, by
            apply Subtype.ext
            show ret ⟨a.val - 1 + 1, _⟩ = l.1
            rw [← ha]
            congr 1
            exact Fin.ext (by simp; omega)⟩)
        have h1 := hu2 l.1 hnotret
        have h2 := hu_deg2' l
        have h3 := G.algebraMap_mem (h l)
        have hsub : ((u l.1, (0 : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))) -
            (algebraMap ℂ A (h l), algebraMap ℂ (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)) (h l))) ∈ G :=
          G.sub_mem h1 h3
        have h4 : (v l, -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (h l))) ∈ G := by
          have hpair_sub : ((u l.1, (0 : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))) -
              (algebraMap ℂ A (h l), algebraMap ℂ (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)) (h l))) =
              (v l, -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (h l))) := by
            apply Prod.ext
            · show u l.1 - algebraMap ℂ A (h l) = v l
              rw [h2]
              abel
            · show (0 : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)) -
                  algebraMap ℂ (MvPowerSeries σ
                    (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)) (h l) =
                  -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (h l))
              rw [zero_sub, ← hCB]
          rw [hpair_sub] at hsub
          exact hsub
        have h5 := G.smul_mem h4 (pair l (Multiplicative.ofAdd δ))
        have smul_neg_CB : ∀ q x, q • (-MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy x)) =
            -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (q * x)) := by
          intro q x
          rw [Algebra.smul_def, ← hCB, mul_neg, ← map_mul, ← map_mul]
        have h5eq : (pair l (Multiplicative.ofAdd δ) •
              (v l, -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (h l)))) =
            (pair l (Multiplicative.ofAdd δ) • v l,
             -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
               (pair l (Multiplicative.ofAdd δ) * h l))) := by
          apply Prod.ext
          · rfl
          · rw [show (pair l (Multiplicative.ofAdd δ) •
                (v l, -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (h l)))).2 =
              (pair l (Multiplicative.ofAdd δ)) •
                -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (h l)) from rfl]
            exact smul_neg_CB _ _
        rwa [h5eq] at h5
      have hzip2 : ∀ T : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
          (∑ l ∈ T, pair l (Multiplicative.ofAdd δ) • v l,
           ∑ l ∈ T, -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
             (pair l (Multiplicative.ofAdd δ) * h l))) =
          ∑ l ∈ T, (pair l (Multiplicative.ofAdd δ) • v l,
             -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
               (pair l (Multiplicative.ofAdd δ) * h l))) := by
        intro T
        induction T using Finset.induction_on with
        | empty => rfl
        | insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          rfl
      have hsum2 : (∑ l ∈ Finset.univ.filter (· ∉ Finset.image efun Finset.univ),
            pair l (Multiplicative.ofAdd δ) • v l,
            ∑ l ∈ Finset.univ.filter (· ∉ Finset.image efun Finset.univ),
              -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (pair l (Multiplicative.ofAdd δ) * h l))) ∈ G := by
        rw [hzip2]
        exact G.sum_mem fun l hl => hout_mem l hl
      have hzero : (∑ l ∈ Finset.univ.filter (· ∉ Finset.image efun Finset.univ),
          -MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
            (pair l (Multiplicative.ofAdd δ) * h l))) = 0 := by
        rw [Finset.sum_neg_distrib]
        have hz : ∑ l ∈ Finset.univ.filter (· ∉ Finset.image efun Finset.univ),
            MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
              (pair l (Multiplicative.ofAdd δ) * h l)) = 0 := by
          rw [← map_sum, ← map_sum, hcompl]
          simp
        rw [hz, neg_zero]
      rw [hzero] at hsum2
      exact hsum2
    have hsplit : ∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
        (pair l (Multiplicative.ofAdd δ)) • v l =
        (∑ l ∈ Finset.univ.filter (· ∈ Finset.image efun Finset.univ),
          (pair l (Multiplicative.ofAdd δ)) • v l) +
        (∑ l ∈ Finset.univ.filter (· ∉ Finset.image efun Finset.univ),
          (pair l (Multiplicative.ofAdd δ)) • v l) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hwin : ∑ l ∈ Finset.univ.filter (· ∈ Finset.image efun Finset.univ),
        (pair l (Multiplicative.ofAdd δ)) • v l = ∑ j : Fin m, pairing j δ • v (efun j) := by
      rw [show Finset.univ.filter (· ∈ Finset.image efun Finset.univ) =
          Finset.image efun Finset.univ by ext l; simp [Finset.mem_image]]
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      exact Finset.sum_congr rfl fun j _ => by rw [hreta j]
    have hX : (∑ j : Fin m, pairing j δ • tt (sucFin hms j)) =
        ∑ j : Fin m, tt (sucFin hms j) *
          MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (pairing j δ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ← hCB]
      exact mul_comm _ _
    have hA1 : (∑ j : Fin m, pairing j δ • (algebraMap ℂ A (h (efun j)) + v (efun j))) =
        algebraMap ℂ A (∑ j : Fin m, cy j * pairing j δ) + ∑ j : Fin m, pairing j δ • v (efun j) := by
      simp only [smul_add]
      rw [Finset.sum_add_distrib, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdiv j, Algebra.smul_def, ← map_mul, mul_comm]
    have hS3 : (algebraMap ℂ A (∑ j : Fin m, cy j * pairing j δ) +
          ∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
            (pair l (Multiplicative.ofAdd δ)) • v l,
        ∑ j : Fin m, tt (sucFin hms j) *
          MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (pairing j δ))) ∈ G := by
      have hmem := G.add_mem himg_sum hout_sum
      have hEq : ((∑ j : Fin m, pairing j δ • (algebraMap ℂ A (h (efun j)) + v (efun j)),
              ∑ j : Fin m, pairing j δ • tt (sucFin hms j)) +
            (∑ l ∈ Finset.univ.filter (· ∉ Finset.image efun Finset.univ),
              pair l (Multiplicative.ofAdd δ) • v l, 0)) =
          (algebraMap ℂ A (∑ j : Fin m, cy j * pairing j δ) +
            ∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
              (pair l (Multiplicative.ofAdd δ)) • v l,
          ∑ j : Fin m, tt (sucFin hms j) *
            MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (pairing j δ))) := by
        apply Prod.ext
        · show (∑ j : Fin m, pairing j δ • (algebraMap ℂ A (h (efun j)) + v (efun j))) +
              (∑ l ∈ Finset.univ.filter (· ∉ Finset.image efun Finset.univ),
                pair l (Multiplicative.ofAdd δ) • v l) = _
          rw [hA1, ← hwin, add_assoc, ← hsplit]
        · show (∑ j : Fin m, pairing j δ • tt (sucFin hms j)) +
              (0 : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)) = _
          rw [hX, add_zero]
      rw [hEq] at hmem
      exact hmem
    have h4 : (algebraMap ℂ A (∑ j : Fin m, cy j * pairing j δ),
        MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (∑ j : Fin m, cy j * pairing j δ))) ∈ G := by
      have h4' : (algebraMap ℂ A (∑ j : Fin m, cy j * pairing j δ),
          algebraMap ℂ (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
            (∑ j : Fin m, cy j * pairing j δ)) ∈ G := G.algebraMap_mem _
      rw [← hCB] at h4'
      exact h4'
    have hpair_sub : ((algebraMap ℂ A (∑ j : Fin m, cy j * pairing j δ) +
          ∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
            (pair l (Multiplicative.ofAdd δ)) • v l,
        ∑ j : Fin m, tt (sucFin hms j) *
          MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (pairing j δ))) -
        (algebraMap ℂ A (∑ j : Fin m, cy j * pairing j δ),
          MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (∑ j : Fin m, cy j * pairing j δ)))) =
        (∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
          (pair l (Multiplicative.ofAdd δ)) • v l,
        (∑ j : Fin m, tt (sucFin hms j) *
          MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (pairing j δ))) -
          MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (∑ j : Fin m, cy j * pairing j δ))) := by
      apply Prod.ext
      · show algebraMap ℂ A (∑ j : Fin m, cy j * pairing j δ) +
            ∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
              (pair l (Multiplicative.ofAdd δ)) • v l -
            algebraMap ℂ A (∑ j : Fin m, cy j * pairing j δ) = _
        exact add_sub_cancel_left _ _
      · rfl
    have hwr' : (∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
        (pair l (Multiplicative.ofAdd δ)) • v l,
        (∑ j : Fin m, tt (sucFin hms j) *
          MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy (pairing j δ))) -
          MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
            (∑ j : Fin m, cy j * pairing j δ))) ∈ G := by
      rw [← hpair_sub]
      exact G.sub_mem hS3 h4
    exact novikovGraph_exp F energy hpos G hL
      (∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
        (pair l (Multiplicative.ofAdd δ)) • v l)
      (expV (Multiplicative.ofAdd δ))
      (fun j : Fin m => tt (sucFin hms j))
      (fun j : Fin m => cy j) (fun j : Fin m => pairing j δ)
      (fun j => hCoeff.divisorAtOrigin j) hwr' (hexpv (Multiplicative.ofAdd δ))
  -- The bulk polynomial extracted from the translated coefficient map.
  have hpoly : ∀ δ : ↥(effectiveNumericalCurveClasses W.structureMap),
      ∃ q : MvPolynomial (Option {i : Fin (s + 1) // m < i.val}) ℂ,
        (↑q : MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ) = f.1.coeff δ :=
    fun δ => RingHom.mem_range.mp (hCoeff.polynomialCoefficients f δ)
  choose p hp using hpoly
  set emb : Option {i : Fin (s + 1) // m < i.val} → Fin (L + 1) := (fun x =>
    match x with | none => 0 | some t => ret t.1) with hemb
  -- Central identity: on retained-bulk profiles, the reduced coefficient is the
  -- polynomial coefficient.
  have hcentral : ∀ (δ : ↥(effectiveNumericalCurveClasses W.structureMap))
      (J : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ), J none = 0 →
      red i j k (Multiplicative.ofAdd δ) (translatedEulerProfileOf ret eQ J) =
        (p δ).coeff J := by
    intro δ J hJ0
    have hguard : ∀ t : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2},
        ((eQ t.1 : ℕ) : ZMod 2) = 1 → translatedEulerProfileOf ret eQ J t ≤ 1 := by
      intro t ht
      show (if h : ∃ i : {i : Fin (s + 1) // m < i.val}, t.1 = ret i.val
            then J (some h.choose) else 0) ≤ 1
      by_cases h0 : ∃ u : {i : Fin (s + 1) // m < i.val}, t.1 = ret u.1
      · obtain ⟨u, hu⟩ := h0
        rw [dif_pos ⟨u, hu⟩]
        obtain ⟨k, hk2, hki⟩ := hdeg u.1 u.2
        exfalso
        have heQ : eQ t.1 = 2 * k := by rw [hu, hretDeg]; exact hki
        have hcast : ((2 : ℕ) : ZMod 2) = 0 := by decide
        have h0'' : ((2 * k : ℕ) : ZMod 2) = 0 := by
          rw [Nat.cast_mul, hcast, zero_mul]
        rw [heQ, h0''] at ht
        exact zero_ne_one ht
      · rw [dif_neg h0]
        exact Nat.zero_le _
    have hg : (fun t => if ht : t ≠ 0 ∧ (eQ t : ℤ) ≠ 2
          then translatedEulerProfileOf ret eQ J ⟨t, ht⟩ else 0) =
        ⇑(Finsupp.mapDomain emb J) := by
      funext t
      show (if ht : t ≠ 0 ∧ (eQ t : ℤ) ≠ 2
            then translatedEulerProfileOf ret eQ J ⟨t, ht⟩ else 0) =
        ⇑(Finsupp.mapDomain emb J) t
      by_cases ht0 : t = 0
      · subst ht0
        rw [dite_eq_right (fun hh : (0 : Fin (L + 1)) ≠ 0 ∧ (eQ 0 : ℤ) ≠ 2 => hh.1 rfl),
          Finsupp.mapDomain_apply]
        show (0 : ℕ) = ∑ a ∈ J.support, Finsupp.single (emb a) (J a) 0
        refine (Finset.sum_eq_zero fun a _ => ?_).symm
        rw [Finsupp.single_apply]
        by_cases ha0 : emb a = 0
        · cases a with
          | none => rw [if_pos rfl]; exact hJ0
          | some u =>
            exfalso
            exact hret_ne_zero u.1
              (fun h0 => by have h2 := u.2; rw [h0] at h2; exact Nat.not_lt_zero m h2) ha0
        · rw [if_neg ha0]
      · by_cases ht2 : (eQ t : ℤ) = 2
        · rw [dite_eq_right (fun hh : t ≠ 0 ∧ (eQ t : ℤ) ≠ 2 => absurd ht2 hh.2), Finsupp.mapDomain_apply]
          show (0 : ℕ) = ∑ a ∈ J.support, Finsupp.single (emb a) (J a) t
          refine (Finset.sum_eq_zero fun a _ => ?_).symm
          rw [Finsupp.single_apply]
          by_cases hat : emb a = t
          · cases a with
            | none => exfalso; exact ht0 hat.symm
            | some u =>
              exfalso
              obtain ⟨k, hk2, hki⟩ := hdeg u.1 u.2
              have he0 : emb (some u) = ret u.1 := rfl
              have he : eQ t = 2 * k := by rw [← hat, he0, hretDeg]; exact hki
              omega
          · rw [if_neg hat]
        · rw [dite_eq_left (⟨ht0, ht2⟩ : t ≠ 0 ∧ (eQ t : ℤ) ≠ 2)]
          show (if h : ∃ i : {i : Fin (s + 1) // m < i.val}, t = ret i.val
                then J (some h.choose) else 0) = ⇑(Finsupp.mapDomain emb J) t
          rw [Finsupp.mapDomain_apply]
          by_cases h0 : ∃ u : {i : Fin (s + 1) // m < i.val}, t = ret u.1
          · rw [dif_pos h0]
            show J (some h0.choose) =
              (∑ a ∈ J.support, Finsupp.single (emb a) (J a) t)
            have hsing : (∑ a ∈ J.support, Finsupp.single (emb a) (J a) t) =
                Finsupp.single (emb (some h0.choose)) (J (some h0.choose)) t := by
              refine Finset.sum_eq_single (some h0.choose) (fun a _ ha => ?_)
                (fun hnot => ?_)
              · cases a with
                | none => rw [Finsupp.single_apply, if_neg (fun he => ht0 he.symm)]
                | some v =>
                  have hne : emb (some v) ≠ t := fun he =>
                    ha (congrArg some
                      (Subtype.ext (ret.injective (he.trans h0.choose_spec))))
                  rw [Finsupp.single_apply, if_neg hne]
              · have hJn : J (some h0.choose) = 0 := by
                  by_contra hne
                  exact hnot (Finsupp.mem_support_iff.mpr hne)
                rw [hJn, Finsupp.single_eq_zero.mpr rfl, Finsupp.zero_apply]
            rw [hsing, show emb (some h0.choose) = t from h0.choose_spec.symm,
              Finsupp.single_eq_same]
          · rw [dif_neg h0]
            show (0 : ℕ) = (∑ a ∈ J.support, Finsupp.single (emb a) (J a) t)
            refine (Finset.sum_eq_zero fun a _ => ?_).symm
            have hne : emb a ≠ t := by
              cases a with
              | none => exact fun he => ht0 he.symm
              | some v => exact fun he => absurd ⟨v, he.symm⟩ h0
            rw [Finsupp.single_apply, if_neg hne]
    rw [hred i j k (Multiplicative.ofAdd δ) (translatedEulerProfileOf ret eQ J),
      if_pos hguard]
    show bulkCorrelatorCoefficient W φQ eQ hQ i j k δ
        (fun t => if ht : t ≠ 0 ∧ (eQ t : ℤ) ≠ 2
          then translatedEulerProfileOf ret eQ J ⟨t, ht⟩ else 0) = _
    rw [hg]
    have hleaf := structureConstantSpecializationLeaf1_even_profile_correlator_of_embedding
      W L m s ret hret0 φQ eQ hQ hunitQ
      (fun u : {i : Fin (s + 1) // m < i.val} => (hdeg u.1 u.2).choose)
      (fun u => (hretDeg u.1).trans (hdeg u.1 u.2).choose_spec.2) i j k δ J
    have hRB : (fun t => complexBettiToTauCeti (TopCat.of (ComplexPoint W.over))
          ((quantumPoincareBasis W φQ).1 (ret t))) =
        (fun j => complexBettiToTauCeti (TopCat.of (ComplexPoint W.over))
          (restrictedBulkInsertion W s φ j)) :=
      funext fun t => congrArg (complexBettiToTauCeti (TopCat.of (ComplexPoint W.over))) (hretPhi t)
    have hS := restrictedCorrelatorSeries_coeff W AW hAW s m φ
      ((quantumPoincareBasis W φQ).1 i) ((quantumPoincareBasis W φQ).1 j)
      ((quantumPoincareBasis W φQ).1 k) δ J
    have hf1 : f.1.coeff δ = (restrictedCorrelatorSeries W AW hAW s m φ
        ((quantumPoincareBasis W φQ).1 i) ((quantumPoincareBasis W φQ).1 j)
        ((quantumPoincareBasis W φQ).1 k)).coeff δ :=
      congrArg (fun g => g.coeff δ) hf
    calc bulkCorrelatorCoefficient W φQ eQ hQ i j k δ ⇑(Finsupp.mapDomain emb J)
        = restrictedProductCoefficient W s m
            (fun t => complexBettiToTauCeti (TopCat.of (ComplexPoint W.over))
              ((quantumPoincareBasis W φQ).1 (ret t))) δ
            (complexBettiToTauCeti (TopCat.of (ComplexPoint W.over))
              ((quantumPoincareBasis W φQ).1 i))
            (complexBettiToTauCeti (TopCat.of (ComplexPoint W.over))
              ((quantumPoincareBasis W φQ).1 j))
            (complexBettiToTauCeti (TopCat.of (ComplexPoint W.over))
              ((quantumPoincareBasis W φQ).1 k)) J := by
          convert hleaf using 2
          · rw [hemb]
            simp only
            funext t
            rw [Finsupp.mapDomain_apply, Finsupp.mapDomain_apply]
            apply Finset.sum_congr rfl
            intro a _
            dsimp only
            cases a with
            | none => rfl
            | some u => rfl
      _ = restrictedProductCoefficient W s m
            (fun j => complexBettiToTauCeti (TopCat.of (ComplexPoint W.over))
              (restrictedBulkInsertion W s φ j)) δ
            (complexBettiToTauCeti (TopCat.of (ComplexPoint W.over))
              ((quantumPoincareBasis W φQ).1 i))
            (complexBettiToTauCeti (TopCat.of (ComplexPoint W.over))
              ((quantumPoincareBasis W φQ).1 j))
            (complexBettiToTauCeti (TopCat.of (ComplexPoint W.over))
              ((quantumPoincareBasis W φQ).1 k)) J := by
          rw [hRB]
      _ = MvPowerSeries.coeff J ((restrictedCorrelatorSeries W AW hAW s m φ
            ((quantumPoincareBasis W φQ).1 i) ((quantumPoincareBasis W φQ).1 j)
            ((quantumPoincareBasis W φQ).1 k)).coeff δ) := hS.symm
      _ = MvPowerSeries.coeff J (f.1.coeff δ) := by rw [hf1]
      _ = (p δ).coeff J := by rw [← hp δ, MvPolynomial.coeff_coe]
  refine novikovGraph_sum F energy G hL (cEval i j k) (ψ f)
    (fun δ P =>
      (red i j k (Multiplicative.ofAdd δ) P *
        Complex.exp (∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
          pair l (Multiplicative.ofAdd δ) * h l)) •
        (cY (Multiplicative.ofAdd δ) * expV (Multiplicative.ofAdd δ) *
          ((fun I => (List.map (fun l => u' l ^ I l)
            (Finset.univ.sort (· ≤ ·))).prod) P)))
    (fun δ P =>
      MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
          (red i j k (Multiplicative.ofAdd δ) P)) *
      MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
          (HahnSeries.single (exponent δ) (1 : ℂ))) *
        (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
          (Finset.univ.sort (· ≤ ·))).prod *
        (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
            (Complex.exp (∑ j : Fin m, cy j * (pairing j) δ))) *
          NormedSpace.exp (∑ j : Fin m,
              tt (sucFin hms j) *
                MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
            MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
              (∑ j : Fin m, cy j * (pairing j) δ)))))
    ?hab
    (fun δ =>
      MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
          (HahnSeries.single (exponent δ) (1 : ℂ))) *
      MvPolynomial.eval₂ (MvPowerSeries.C.comp (translatedEulerCoeffB energy))
        (tt ∘ (fun i : Option {i : Fin (s + 1) // m < i.val} => Option.elim' 0 Subtype.val i))
        (p δ) *
        (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
            (Complex.exp (∑ j : Fin m, cy j * (pairing j) δ))) *
          NormedSpace.exp (∑ j : Fin m,
              tt (sucFin hms j) *
                MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
            MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
              (∑ j : Fin m, cy j * (pairing j) δ)))))
    (fun δ =>
      ((p δ).support.filter (fun J => J none = 0)).image (translatedEulerProfileOf ret eQ))
    ?ht ?hfin ?hx ?hs
  case hab =>
    intro δ P
    show ((red i j k (Multiplicative.ofAdd δ) P *
        Complex.exp (∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
          pair l (Multiplicative.ofAdd δ) * h l)) •
        (cY (Multiplicative.ofAdd δ) * expV (Multiplicative.ofAdd δ) *
          ((fun I => (List.map (fun l => u' l ^ I l)
            (Finset.univ.sort (· ≤ ·))).prod) P)),
      (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
          (red i j k (Multiplicative.ofAdd δ) P)) *
        MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
          (HahnSeries.single (exponent δ) (1 : ℂ))) *
          (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
            (Finset.univ.sort (· ≤ ·))).prod *
          (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
              (Complex.exp (∑ j : Fin m, cy j * (pairing j) δ))) *
            NormedSpace.exp (∑ j : Fin m,
                tt (sucFin hms j) *
                  MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
              MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (∑ j : Fin m, cy j * (pairing j) δ)))))) ∈ G
    have hsumδ : (∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) = 2},
        pair l (Multiplicative.ofAdd δ) * h l) =
        ∑ j : Fin m, cy j * (pairing j) δ := hsum (Multiplicative.ofAdd δ)
    rw [hsumδ]
    -- The factor product lies in G.
    have hpairs : ∀ (lst : List {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2})
        (Q : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} → ℕ),
        (∀ l ∈ lst, (u' l, translatedEulerImg energy (m := m) ret eQ tt l) ∈ G) →
        ((lst.map fun l => u' l ^ Q l).prod,
         (lst.map fun l => translatedEulerImg energy (m := m) ret eQ tt l ^ Q l).prod) ∈ G := by
      intro lst Q hmem
      induction lst with
      | nil => exact G.one_mem
      | cons l ls ih =>
        have hl := hmem l List.mem_cons_self
        have hlpow : ∀ n : ℕ,
            (u' l ^ n, translatedEulerImg energy (m := m) ret eQ tt l ^ n) ∈ G := by
          intro n
          induction n with
          | zero => rw [pow_zero, pow_zero]; exact G.one_mem
          | succ k ihk =>
            rw [pow_succ, pow_succ]
            exact G.mul_mem ihk hl
        have ih' := ih (fun a ha => hmem a (List.mem_cons_of_mem l ha))
        rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
        exact G.mul_mem (hlpow (Q l)) ih'
    have hl0 : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2},
        (u' l, translatedEulerImg energy (m := m) ret eQ tt l) ∈ G := by
      intro l
      by_cases h0 : ∃ u : {i : Fin (s + 1) // m < i.val}, l.1 = ret u.1
      · have h1 : translatedEulerImg energy (m := m) ret eQ tt l
            = (if h : ∃ i : {i : Fin (s + 1) // m < i.val}, l.1 = ret i.val
              then tt h.choose.val else 0) := rfl
        rw [h1, dif_pos h0, ← hu_degne' l]
        rw [congrArg u h0.choose_spec]
        exact hu1 h0.choose.val
      · have h1 : translatedEulerImg energy (m := m) ret eQ tt l =
            (if h : ∃ i : {i : Fin (s + 1) // m < i.val}, l.1 = ret i.val
              then tt h.choose.val else 0) := rfl
        rw [h1, dif_neg h0, ← hu_degne' l]
        apply hu2 l.1
        rintro ⟨a, ha⟩
        have ha0 : a ≠ 0 := fun h0 => l.2.1 (by rw [← ha, h0, hret0])
        have ha_ge : 1 ≤ a.val := Nat.pos_of_ne_zero (fun h0 => ha0 (Fin.ext h0))
        by_cases ha_le : a.val ≤ m
        · have h2 : deg a = 2 := hdeg2 a ha_ge ha_le
          have h4 : eQ l.1 = 2 := by rw [← ha, hretDeg, h2]
          exact l.2.2 (by exact_mod_cast h4)
        · exact h0 ⟨⟨a, Nat.lt_of_not_le ha_le⟩, ha.symm⟩
    have hmono := hpairs (Finset.univ.sort (· ≤ ·)) P (fun l _ => hl0 l)
    have hwBase : (cY (Multiplicative.ofAdd δ) * expV (Multiplicative.ofAdd δ) *
              ((fun I => (List.map (fun l => u' l ^ I l)
                (Finset.univ.sort (· ≤ ·))).prod) P),
            MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
              (HahnSeries.single (exponent δ) (1 : ℂ))) *
            NormedSpace.exp (∑ j : Fin m,
                tt (sucFin hms j) *
                  MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
              MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (∑ j : Fin m, cy j * (pairing j) δ))) *
            (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
                (Finset.univ.sort (· ≤ ·))).prod) ∈ G := by
      have h1 : ((cY (Multiplicative.ofAdd δ), MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
              (HahnSeries.single (exponent δ) (1 : ℂ)))) *
            ((expV (Multiplicative.ofAdd δ), NormedSpace.exp (∑ j : Fin m,
                tt (sucFin hms j) *
                  MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
              MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (∑ j : Fin m, cy j * (pairing j) δ)))) *
              ((List.map (fun l => u' l ^ P l) (Finset.univ.sort (· ≤ ·))).prod,
              (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
                (Finset.univ.sort (· ≤ ·))).prod))) =
          (cY (Multiplicative.ofAdd δ) * expV (Multiplicative.ofAdd δ) *
              ((fun I => (List.map (fun l => u' l ^ I l)
                (Finset.univ.sort (· ≤ ·))).prod) P),
            MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
              (HahnSeries.single (exponent δ) (1 : ℂ))) *
            NormedSpace.exp (∑ j : Fin m,
                tt (sucFin hms j) *
                  MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
              MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (∑ j : Fin m, cy j * (pairing j) δ))) *
            (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
                (Finset.univ.sort (· ≤ ·))).prod) := by
        apply Prod.ext
        · show cY (Multiplicative.ofAdd δ) * (expV (Multiplicative.ofAdd δ) *
              (List.map (fun l => u' l ^ P l) (Finset.univ.sort (· ≤ ·))).prod) =
            cY (Multiplicative.ofAdd δ) * expV (Multiplicative.ofAdd δ) *
              ((fun I => (List.map (fun l => u' l ^ I l)
                (Finset.univ.sort (· ≤ ·))).prod) P)
          rw [mul_assoc]
        · show MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
              (HahnSeries.single (exponent δ) (1 : ℂ))) *
            (NormedSpace.exp (∑ j : Fin m,
                tt (sucFin hms j) *
                  MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
              MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (∑ j : Fin m, cy j * (pairing j) δ))) *
            (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
                (Finset.univ.sort (· ≤ ·))).prod) =
            MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
              (HahnSeries.single (exponent δ) (1 : ℂ))) *
            NormedSpace.exp (∑ j : Fin m,
                tt (sucFin hms j) *
                  MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
              MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (∑ j : Fin m, cy j * (pairing j) δ))) *
            (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
                (Finset.univ.sort (· ≤ ·))).prod
          rw [mul_assoc]
      rw [← h1]
      exact G.mul_mem (hq δ) (G.mul_mem (hexpv_all δ) hmono)
    have hz : ((red i j k (Multiplicative.ofAdd δ) P *
              Complex.exp (∑ j : Fin m, cy j * (pairing j) δ)) •
            (cY (Multiplicative.ofAdd δ) * expV (Multiplicative.ofAdd δ) *
              ((fun I => (List.map (fun l => u' l ^ I l)
                (Finset.univ.sort (· ≤ ·))).prod) P)),
            MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (red i j k (Multiplicative.ofAdd δ) P)) *
              MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
              (HahnSeries.single (exponent δ) (1 : ℂ))) *
                (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
                (Finset.univ.sort (· ≤ ·))).prod *
                (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                    (Complex.exp (∑ j : Fin m, cy j * (pairing j) δ))) *
                  NormedSpace.exp (∑ j : Fin m,
                tt (sucFin hms j) *
                  MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
              MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (∑ j : Fin m, cy j * (pairing j) δ))))) =
          ((algebraMap ℂ A (red i j k (Multiplicative.ofAdd δ) P *
              Complex.exp (∑ j : Fin m, cy j * (pairing j) δ)),
            algebraMap ℂ (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
              (red i j k (Multiplicative.ofAdd δ) P *
                Complex.exp (∑ j : Fin m, cy j * (pairing j) δ))) *
          (cY (Multiplicative.ofAdd δ) * expV (Multiplicative.ofAdd δ) *
              ((fun I => (List.map (fun l => u' l ^ I l)
                (Finset.univ.sort (· ≤ ·))).prod) P),
            MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
              (HahnSeries.single (exponent δ) (1 : ℂ))) *
            NormedSpace.exp (∑ j : Fin m,
                tt (sucFin hms j) *
                  MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
              MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (∑ j : Fin m, cy j * (pairing j) δ))) *
            (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
                (Finset.univ.sort (· ≤ ·))).prod)) := by
      apply Prod.ext
      · show ((red i j k (Multiplicative.ofAdd δ) P *
              Complex.exp (∑ j : Fin m, cy j * (pairing j) δ))) •
              (cY (Multiplicative.ofAdd δ) * expV (Multiplicative.ofAdd δ) *
              ((fun I => (List.map (fun l => u' l ^ I l)
                (Finset.univ.sort (· ≤ ·))).prod) P)) =
            algebraMap ℂ A (red i j k (Multiplicative.ofAdd δ) P *
              Complex.exp (∑ j : Fin m, cy j * (pairing j) δ)) *
              (cY (Multiplicative.ofAdd δ) * expV (Multiplicative.ofAdd δ) *
              ((fun I => (List.map (fun l => u' l ^ I l)
                (Finset.univ.sort (· ≤ ·))).prod) P))
        rw [Algebra.smul_def]
      · show MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (red i j k (Multiplicative.ofAdd δ) P)) *
              MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
              (HahnSeries.single (exponent δ) (1 : ℂ))) *
                (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
                (Finset.univ.sort (· ≤ ·))).prod *
                (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                    (Complex.exp (∑ j : Fin m, cy j * (pairing j) δ))) *
                  NormedSpace.exp (∑ j : Fin m,
                tt (sucFin hms j) *
                  MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
              MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (∑ j : Fin m, cy j * (pairing j) δ)))) =
            algebraMap ℂ (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
              (red i j k (Multiplicative.ofAdd δ) P *
                Complex.exp (∑ j : Fin m, cy j * (pairing j) δ)) *
              (MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
              (HahnSeries.single (exponent δ) (1 : ℂ))) *
            NormedSpace.exp (∑ j : Fin m,
                tt (sucFin hms j) *
                  MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
              MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (∑ j : Fin m, cy j * (pairing j) δ))) *
            (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
                (Finset.univ.sort (· ≤ ·))).prod)
        rw [← hCB, map_mul (translatedEulerCoeffB energy), map_mul]
        ring
    rw [hz]
    exact G.mul_mem (G.algebraMap_mem _) hwBase
  case ht =>
    intro δ T' hsub
    show ∑ P ∈ T',
        (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
          (red i j k (Multiplicative.ofAdd δ) P)) *
        MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
          (HahnSeries.single (exponent δ) (1 : ℂ))) *
          (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
            (Finset.univ.sort (· ≤ ·))).prod *
          (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
              (Complex.exp (∑ j : Fin m, cy j * (pairing j) δ))) *
            NormedSpace.exp (∑ j : Fin m,
                tt (sucFin hms j) *
                  MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
              MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (∑ j : Fin m, cy j * (pairing j) δ))))) =
      (MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
          (HahnSeries.single (exponent δ) (1 : ℂ))) *
        MvPolynomial.eval₂ (MvPowerSeries.C.comp (translatedEulerCoeffB energy))
          (tt ∘ (fun i : Option {i : Fin (s + 1) // m < i.val} => Option.elim' 0 Subtype.val i))
          (p δ) *
        (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
            (Complex.exp (∑ j : Fin m, cy j * (pairing j) δ))) *
          NormedSpace.exp (∑ j : Fin m,
              tt (sucFin hms j) *
                MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
            MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
              (∑ j : Fin m, cy j * (pairing j) δ)))))
    -- Off-profile terms vanish.
    have hb_off : ∀ P : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} → ℕ,
        P ∉ ((p δ).support.filter (fun J => J none = 0)).image
          (translatedEulerProfileOf ret eQ) →
        (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
            (red i j k (Multiplicative.ofAdd δ) P)) *
          MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
            (HahnSeries.single (exponent δ) (1 : ℂ))) *
            (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
              (Finset.univ.sort (· ≤ ·))).prod *
            (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (Complex.exp (∑ j : Fin m, cy j * (pairing j) δ))) *
              NormedSpace.exp (∑ j : Fin m,
                  tt (sucFin hms j) *
                    MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
                MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                  (∑ j : Fin m, cy j * (pairing j) δ))))) = 0 := by
      intro P hP
      by_cases hsome : ∃ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2},
          P l ≠ 0 ∧ ¬∃ u : {i : Fin (s + 1) // m < i.val}, l.1 = ret u.1
      · obtain ⟨l, hlP, hlnot⟩ := hsome
        have himg : translatedEulerImg energy (m := m) ret eQ tt l = 0 := by
          show (if h : ∃ i : {i : Fin (s + 1) // m < i.val}, l.1 = ret i.val
            then tt h.choose.val else 0) = 0
          exact dite_eq_right hlnot
        have hzero : (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
            (Finset.univ.sort (· ≤ ·))).prod = 0 := by
          rw [← List.prod_toFinset _ (Finset.sort_nodup Finset.univ (· ≤ ·)),
            Finset.sort_toFinset]
          exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [himg, zero_pow hlP])
        rw [hzero, mul_zero, zero_mul]
      · have hP0 : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2},
            (¬∃ u : {i : Fin (s + 1) // m < i.val}, l.1 = ret u.1) → P l = 0 := by
          intro l hl
          by_contra hP
          exact hsome ⟨l, hP, hl⟩
        let J' : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm
            (fun u : Option {i : Fin (s + 1) // m < i.val} =>
              Option.elim' 0 (fun v => P (⟨ret v.1,
                hret_ne_zero v.1 (fun h0 => by have h2 := v.2; rw [h0] at h2; exact Nat.not_lt_zero m h2),
                hne2_bulk v.1 v.2⟩)) u)
        have hJ'none : J' none = 0 :=
          congrFun (Finsupp.coe_equivFunOnFinite_symm _) none
        have hJ'app : ∀ v : {i : Fin (s + 1) // m < i.val},
            J' (some v) = P (⟨ret v.1,
              hret_ne_zero v.1 (fun h0 => by have h2 := v.2; rw [h0] at h2; exact Nat.not_lt_zero m h2),
              hne2_bulk v.1 v.2⟩) :=
          fun v => congrFun (Finsupp.coe_equivFunOnFinite_symm _) (some v)
        have hprofile : translatedEulerProfileOf ret eQ J' = P := by
          funext l
          show (if h : ∃ i : {i : Fin (s + 1) // m < i.val}, l.1 = ret i.val
                then J' (some h.choose) else 0) = P l
          by_cases h0 : ∃ u : {i : Fin (s + 1) // m < i.val}, l.1 = ret u.1
          · rw [dif_pos h0, hJ'app]
            have h2 : (⟨ret h0.choose.1,
                hret_ne_zero h0.choose.1 (fun h0' => by have h2 := h0.choose.2; rw [h0'] at h2; exact Nat.not_lt_zero m h2),
                hne2_bulk h0.choose.1 h0.choose.2⟩ :
                {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2}) = l :=
              Subtype.ext h0.choose_spec.symm
            rw [h2]
          · rw [dif_neg h0]
            exact (hP0 l h0).symm
        have hnotmem : J' ∉ (p δ).support.filter (fun J => J none = 0) := by
          intro hmem
          exact hP (Finset.mem_image.mpr ⟨J', hmem, hprofile⟩)
        have hcoeff0 : (p δ).coeff J' = 0 := by
          by_contra hne
          have hsupp : J' ∈ (p δ).support := MvPolynomial.mem_support_iff.mpr hne
          exact hnotmem (Finset.mem_filter.mpr ⟨hsupp, hJ'none⟩)
        have hcen := hcentral δ J' hJ'none
        rw [← hprofile, hcen, hcoeff0, map_zero, map_zero, zero_mul]
        ring
    have hsumEq : ∑ P ∈ T',
        (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
            (red i j k (Multiplicative.ofAdd δ) P)) *
          MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
            (HahnSeries.single (exponent δ) (1 : ℂ))) *
            (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
              (Finset.univ.sort (· ≤ ·))).prod *
            (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (Complex.exp (∑ j : Fin m, cy j * (pairing j) δ))) *
              NormedSpace.exp (∑ j : Fin m,
                  tt (sucFin hms j) *
                    MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
                MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                  (∑ j : Fin m, cy j * (pairing j) δ))))) =
        ∑ P ∈ ((p δ).support.filter (fun J => J none = 0)).image
            (translatedEulerProfileOf ret eQ),
        (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
            (red i j k (Multiplicative.ofAdd δ) P)) *
          MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
            (HahnSeries.single (exponent δ) (1 : ℂ))) *
            (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^ P l)
              (Finset.univ.sort (· ≤ ·))).prod *
            (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                (Complex.exp (∑ j : Fin m, cy j * (pairing j) δ))) *
              NormedSpace.exp (∑ j : Fin m,
                  tt (sucFin hms j) *
                    MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
                MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
                  (∑ j : Fin m, cy j * (pairing j) δ))))) :=
      (Finset.sum_subset hsub (fun P _ hP => hb_off P hP)).symm
    rw [hsumEq]
    have hinjOnT : Set.InjOn (translatedEulerProfileOf ret eQ)
        (↑((p δ).support.filter (fun J => J none = 0)) :
          Set (Option {i : Fin (s + 1) // m < i.val} →₀ ℕ)) := by
      intro J₁ hJ₁ J₂ hJ₂ heq
      have hJ₁0 := (Finset.mem_filter.mp hJ₁).2
      have hJ₂0 := (Finset.mem_filter.mp hJ₂).2
      have key : ∀ (J : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ)
          (v : {i : Fin (s + 1) // m < i.val}),
          translatedEulerProfileOf ret eQ J
            ⟨ret v.1, hret_ne_zero v.1 (fun h0 => by have h2 := v.2; rw [h0] at h2; exact Nat.not_lt_zero m h2),
              hne2_bulk v.1 v.2⟩ = J (some v) := by
        intro J W
        have hprof : translatedEulerProfileOf ret eQ J
            ⟨ret W.1, hret_ne_zero W.1 (fun h0 => by have h2 := W.2; rw [h0] at h2; exact Nat.not_lt_zero m h2),
              hne2_bulk W.1 W.2⟩ =
            (if h : ∃ i : {i : Fin (s + 1) // m < i.val}, ret W.1 = ret i.val
              then J (some h.choose) else 0) := rfl
        have hh : ∃ u : {i : Fin (s + 1) // m < i.val},
            ret W.1 = ret u.1 := ⟨W, rfl⟩
        rw [hprof, dif_pos hh]
        have hspec := hh.choose_spec
        have hval : hh.choose.1 = W.1 := (ret.injective hspec).symm
        rw [show hh.choose = W from Subtype.ext hval]
      refine Finsupp.ext fun u => ?_
      cases u with
      | none => rw [hJ₁0, hJ₂0]
      | some v =>
        have hc := congrFun heq
          (⟨ret v.1, hret_ne_zero v.1 (fun h0 => by have h2 := v.2; rw [h0] at h2; exact Nat.not_lt_zero m h2),
            hne2_bulk v.1 v.2⟩ :
            {l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2})
        rw [key J₁ v, key J₂ v] at hc
        exact hc
    rw [Finset.sum_image hinjOnT]
    -- Expand each summand back to the polynomial-coefficient form.
    -- Summand expansion and final assembly.
    let SC : ℂ := ∑ j : Fin m, cy j * (pairing j) δ
    let SCexp : ℂ := Complex.exp SC
    let SCexpC : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) :=
      MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy SCexp)
    let CC : (Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) →
        MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) :=
      fun J => MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((p δ).coeff J))
    let D : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) :=
      NormedSpace.exp (∑ j : Fin m,
        tt (sucFin hms j) *
          MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy ((pairing j) δ)) -
        MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy SC))
    let Sng : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) :=
      MvPowerSeries.C (σ := σ) (TauCeti.NovikovSeries.single (push δ)
        (HahnSeries.single (exponent δ) (1 : ℂ)))
    let F : (Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) →
        MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) :=
      fun J => (List.map (fun l => (translatedEulerImg energy (m := m) ret eQ tt l) ^
          translatedEulerProfileOf ret eQ J l)
        (Finset.univ.sort (· ≤ ·))).prod
    let supp : Finset (Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) :=
      (p δ).support.filter (fun J => J none = 0)
    let PROD : (Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) →
        MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) :=
      fun J => ∏ u : {i : Fin (s + 1) // m < i.val}, tt u.1 ^ J (some u)
    have hM'f : ∀ J, F J = ∏ u : {i : Fin (s + 1) // m < i.val}, tt u.1 ^ J (some u) :=
      fun J => translatedEulerProd_eq_prod energy ret eQ tt hret_ne_zero hne2_bulk J
    have hper : ∀ J ∈ supp,
        (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
            (red i j k (Multiplicative.ofAdd δ) (translatedEulerProfileOf ret eQ J))) *
          Sng *
            F J *
            (SCexpC *
              D)) =
        Sng *
          (CC J *
            PROD J) *
          (SCexpC *
            D) := by
      intro J hJ
      have hJ0e := (Finset.mem_filter.mp hJ).2
      have hcen := hcentral δ J hJ0e
      rw [hcen, hM'f J]
      rw [mul_comm
          (CC J)
          (Sng),
        mul_assoc
          (Sng)
          (CC J)
          (PROD J)]
    have hsum_eq : ∑ J ∈ supp,
        (MvPowerSeries.C (σ := σ) (translatedEulerCoeffB energy
            (red i j k (Multiplicative.ofAdd δ) (translatedEulerProfileOf ret eQ J))) *
          Sng *
            F J *
            (SCexpC *
              D)) =
        ∑ J ∈ supp,
        Sng *
          (CC J *
            PROD J) *
          (SCexpC *
            D) :=
      Finset.sum_congr rfl hper
    rw [hsum_eq]
    have hfact : ∑ J ∈ supp,
        Sng *
          ((CC J *
            PROD J)) *
          (SCexpC *
            D) =
        Sng *
          (∑ J ∈ supp,
            CC J *
              PROD J) *
          (SCexpC *
            D) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hfact]
    have heval : MvPolynomial.eval₂ (MvPowerSeries.C.comp (translatedEulerCoeffB energy))
        (tt ∘ (fun i : Option {i : Fin (s + 1) // m < i.val} => Option.elim' 0 Subtype.val i))
        (p δ) =
        ∑ J ∈ supp,
          CC J *
            PROD J :=
      translatedEulerEvalCoeff_sum W AW hAW s m hms deg hdeg φ L φQ i j k energy tt δ f hf p hp
    rw [← heval]
  case hfin =>
    intro m'
    have hinj : Function.Injective
        (fun p : ↥(effectiveNumericalCurveClasses W.over.hom) ×
          ({l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} → ℕ) =>
          (Multiplicative.ofAdd p.1, p.2)) := by
      intro a b hba
      refine Prod.ext (Multiplicative.ofAdd.injective (congrArg Prod.fst hba))
        (congrArg Prod.snd hba)
    exact Set.Finite.subset (Set.Finite.preimage hinj.injOn (hfinPred i j k m')) Set.Subset.rfl
  case hx =>
    intro m' U hU
    have hinj : Function.Injective
        (fun p : ↥(effectiveNumericalCurveClasses W.over.hom) ×
          ({l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} → ℕ) =>
          (Multiplicative.ofAdd p.1, p.2)) := by
      intro a b hba
      refine Prod.ext (Multiplicative.ofAdd.injective (congrArg Prod.fst hba))
        (congrArg Prod.snd hba)
    have h := hcapprox i j k m'
      (U.image (fun p : ↥(effectiveNumericalCurveClasses W.over.hom) ×
        ({l : Fin (L + 1) // l ≠ 0 ∧ (eQ l : ℤ) ≠ 2} → ℕ) =>
        (Multiplicative.ofAdd p.1, p.2))) (by
        intro q hq
        refine Finset.mem_image.mpr
          ⟨(Multiplicative.toAdd q.1, q.2), ?_,
            Prod.ext (ofAdd_toAdd q.1) rfl⟩
        exact hU _ hq)
    rw [Finset.sum_image (fun a _ b _ hba => hinj hba)] at h
    exact h
  case hs =>
    intro I β
    exact hCoeff.coefficients f p hp I β

end HodgeAtoms
