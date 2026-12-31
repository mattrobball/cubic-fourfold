module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution_public.novikovBulkSubstitution_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_series_substitution_public.centerLaurentSeriesSubstitutionSpec
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_series_substitution_public.centerLaurentSeriesSubstitutionSpec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped BigOperators Classical TensorProduct DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open BlowupCoefficientRings

attribute [local irreducible] novikovRing actualZBulkSeriesRing zBulkSeriesRing zBulkSeriesCoefficient

/-- Transport along an equality of algebra objects, read backwards. -/
private theorem eq_eqToHom_of_cast_eq {R : Type} [CommRing R] {T B : AlgCat R} (h : T = B)
    (x : T) (y : B) (hxy : (h ▸ x : B) = y) : x = (eqToHom h.symm).hom y := by
  subst h
  exact hxy

/-- A monomial index of a signed bulk series with trivial exponent carries no power of `z` and no
bulk variable. -/
private theorem index_eq_of_exponent_eq_zero {L : ℕ} {M : Type} {p q : Fin (L + 1) → Prop}
    (m : (ℕ × M) × (({i // p i} →₀ ℕ) × Finset {i // q i}))
    (addZ : {i // p i} ↪ WithBot (Fin (L + 1)))
    (h : Finsupp.single ⊥ m.1.1 + m.2.1.embDomain addZ +
      ∑ i ∈ m.2.2, Finsupp.single (↑i.1 : WithBot (Fin (L + 1))) 1 = 0)
    (c : M) (hc : m.1.2 = c) : m = ((0, c), (0, ∅)) := by
  obtain ⟨⟨k, c'⟩, J1, J2⟩ := m
  dsimp only at h hc
  rw [add_eq_zero, add_eq_zero] at h
  obtain ⟨⟨hk, hJ1⟩, hJ2⟩ := h
  have hk' : k = 0 := Finsupp.single_eq_zero.mp hk
  have hJ1' : J1 = 0 := by
    apply Finsupp.embDomain_injective addZ
    rw [Finsupp.embDomain_zero]
    exact hJ1
  have hJ2' : J2 = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
    exact one_ne_zero (Finsupp.single_eq_zero.mp (Finset.sum_eq_zero_iff.mp hJ2 i hi))
  rw [hk', hJ1', hJ2', hc]

set_option cleanup.letToHave false in
/-- The completed coefficient substitution sends the curve monomial of a class to the monomial of
the image of that class. -/
@[blueprint "HodgeAtoms.novikovBulkSubstitution_curveMonomial"]
theorem novikovBulkSubstitution_curveMonomial
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt : ∀ c, 0 ≤ wt c)
    (κ : effectiveNumericalCurveClasses Y.over.hom →+ C) (hκ : Function.Injective κ)
    (hfinite : ∀ B : ℝ, {m | wt (κ m) ≤ B}.Finite)
    (hdeg : ∀ m, degC (κ m) = novikov_ring.actualNovikovGrading Y.over
      (TopologicalSpace.dim Y.over.left) m)
    (T : AlgCat ℂ)
    (hT : (coneBulkGradedCompletion ℂ (Polynomial ℂ)
      (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2))
      (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
      (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)))
      (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
      C degC wt hwt d).algebra = T)
    (m₀ : effectiveNumericalCurveClasses Y.over.hom) :
    let target := coneBulkGradedCompletion ℂ (Polynomial ℂ)
      (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2))
      (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
      (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)))
      (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
      C degC wt hwt d
    (novikovBulkSubstitution_exists Y A hA L φ e hφ hunit d j hj hdegree C degC wt hwt κ hκ
        hfinite hdeg T hT).exists.choose
        (actualZBulkCurveMonomial Y A hA L φ e hφ hunit m₀) =
      (eqToHom (target.algebra_eq.symm.trans hT)).hom
        (degreewiseCompletionCanonicalMap target.quotData
          (((1 : Polynomial ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (κ m₀) (1 : ℂ)) ⊗ₜ[ℂ] 1)) := by
  intro target
  have spec := (novikovBulkSubstitution_exists Y A hA L φ e hφ hunit d j hj hdegree C degC wt hwt
    κ hκ hfinite hdeg T hT).exists.choose_spec
  refine eq_eqToHom_of_cast_eq (hT.symm.trans target.algebra_eq) _ _ ?_
  refine degreewiseCompletion_ext_of_limπ target.quotData fun w N => ?_
  obtain ⟨s, hs⟩ := spec (actualZBulkCurveMonomial Y A hA L φ e hφ hunit m₀) w N
  let Eτ := {i : Fin (L + 1) // Even (e i)}
  let Oτ := {i : Fin (L + 1) // Odd (e i)}
  let m1 : (ℕ × effectiveNumericalCurveClasses Y.over.hom) × ((Eτ →₀ ℕ) × Finset Oτ) :=
    ((0, m₀), (0, ∅))
  refine (hs (insert m1 s) (Finset.subset_insert _ _)).trans ?_
  refine congrArg (fun z => (target.quotData.quotientTower w).limπ N
    (degreewiseCompletionComponent target.quotData
      (degreewiseCompletionCanonicalMap target.quotData z) w)) ?_
  refine (Finset.sum_eq_single m1 (fun m' _ hne => ?_)
    (fun h => absurd (Finset.mem_insert_self _ _) h)).trans ?_
  · refine (congrArg (· • _) ?_).trans (zero_smul ℂ _)
    dsimp only
    split_ifs with h
    · delta actualZBulkCurveMonomial
      dsimp only
      refine apply_zBulkSeriesCoefficient_subalgebra_coeff
        (T := TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses Y.over.hom)
          (energyOnEffectiveNumericalClasses Y.over.hom A))
        (M := effectiveNumericalCurveClasses Y.over.hom)
        (R := novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA)
        (coeff := fun y m => y.coeff m)
        (pieces := _) (grading := _)
        (d := fun i => 2 - (e i : ℤ))
        (ε := fun i => (e i : ZMod 2))
        (hEven := _) (hParity := _)
        (m := m'.1.2)
        (w₀ := novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) m₀)
        (r := _) (hr := ?_) (h0 := TauCeti.NovikovSeries.coeff_zero _)
        (w := _) (I := _) (hI := _) (c := 0)
        (hc := fun hw hJ => ?_) (hc' := fun _ => rfl)
      · exact TauCeti.NovikovSeries.single_mem_gradeBy _ m₀ (1 : ℂ)
      · exact TauCeti.NovikovSeries.coeff_single_of_ne
          (fun hc => hne (index_eq_of_exponent_eq_zero m' _ hJ m₀ hc)) (1 : ℂ)
    · rfl
  · dsimp only [m1]
    simp only [Finsupp.single_zero, Finsupp.embDomain_zero, Finset.sum_empty, add_zero,
      Finset.map_empty]
    rw [dif_pos (fun i _ => by simp)]
    delta actualZBulkCurveMonomial
    dsimp only
    refine (congrArg (· • _) ?_).trans (one_smul ℂ _ |>.trans ?_)
    · refine apply_zBulkSeriesCoefficient_subalgebra_coeff
        (T := TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses Y.over.hom)
          (energyOnEffectiveNumericalClasses Y.over.hom A))
        (M := effectiveNumericalCurveClasses Y.over.hom)
        (R := novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA)
        (coeff := fun y m => y.coeff m)
        (pieces := _) (grading := _)
        (d := fun i => 2 - (e i : ℤ))
        (ε := fun i => (e i : ZMod 2))
        (hEven := _) (hParity := _)
        (m := m₀)
        (w₀ := novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) m₀)
        (r := _) (hr := ?_) (h0 := TauCeti.NovikovSeries.coeff_zero _)
        (w := _) (I := _) (hI := _) (c := 1)
        (hc := fun _ _ => ?_) (hc' := ?_)
      · exact TauCeti.NovikovSeries.single_mem_gradeBy _ m₀ (1 : ℂ)
      · exact TauCeti.NovikovSeries.coeff_single_same m₀ (1 : ℂ)
      · intro h
        exact absurd ⟨by simp [CountableSuperPolynomialAlgebra.monomialBidegree], rfl⟩ h
    · have hsign : ∀ (β : Type) (dec : DecidableEq β) (fin : Fintype β) (sub : Subsingleton β)
          (σ : Equiv.Perm β), @Equiv.Perm.sign β dec fin σ = 1 := by
        intro β dec fin sub σ
        letI : DecidableEq β := dec
        letI : Fintype β := fin
        letI : Subsingleton β := sub
        rw [Subsingleton.elim σ 1, map_one]
      rw [hsign]
      · simp [Module.Basis.tensorProduct_apply, ExteriorAlgebra.basis_apply,
          Polynomial.coe_basisMonomials, MvPolynomial.coe_basisMonomials,
          AddMonoidAlgebra.basis_apply, Algebra.TensorProduct.one_def, Units.smul_def]
      · refine ⟨fun x y => Fin.ext ?_⟩
        have hx := x.isLt
        simp [Finset.card_empty] at hx

set_option cleanup.letToHave false in
/-- A center substitution sends the curve monomial of a class to the monomial of the image class,
with the Laurent variable to the power of the substitution exponent. -/
@[blueprint "HodgeAtoms.centerSubstitution_curveMonomial"]
theorem centerSubstitution_curveMonomial
    (Z : SmoothProjectiveComplexVariety)
    (AZ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme)
    (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hd : ∀ i, d (j i) = e i)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ)
    (wt : C →+ ℝ) (degA : ℤ)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (tgt : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (π : effectiveNumericalCurveClasses Z.over.hom →+ C)
    (ν : effectiveNumericalCurveClasses Z.over.hom →+ ℤ)
    (T : AlgCat ℂ) (F : actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit →+* T)
    (hF : centerLaurentSeriesSubstitutionSpec Z AZ hAZ L φ e hφ hunit d j hj hd
      C degC wt degA laur tgt π ν T F)
    (m₀ : effectiveNumericalCurveClasses Z.over.hom) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∃ hT : tgt.algebra = T,
      F (actualZBulkCurveMonomial Z AZ hAZ L φ e hφ hunit m₀) =
        (eqToHom (tgt.algebra_eq.symm.trans hT)).hom
          (degreewiseCompletionCanonicalMap tgt.quotData
            ((laur.2.2.2.2.1.2.1 (LaurentPolynomial.T (ν m₀)) ⊗ₜ[ℂ]
              AddMonoidAlgebra.single (π m₀) (1 : ℂ)) ⊗ₜ[ℂ] 1)) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨hT, -, spec⟩ := hF
  refine ⟨hT, eq_eqToHom_of_cast_eq (hT.symm.trans tgt.algebra_eq) _ _ ?_⟩
  refine degreewiseCompletion_ext_of_limπ tgt.quotData fun w N => ?_
  obtain ⟨s, hs⟩ := spec (actualZBulkCurveMonomial Z AZ hAZ L φ e hφ hunit m₀) w N
  let Eτ := {i : Fin (L + 1) // Even (e i)}
  let Oτ := {i : Fin (L + 1) // Odd (e i)}
  let m1 : (ℕ × effectiveNumericalCurveClasses Z.over.hom) × ((Eτ →₀ ℕ) × Finset Oτ) :=
    ((0, m₀), (0, ∅))
  refine (hs (insert m1 s) (Finset.subset_insert _ _)).trans ?_
  refine congrArg (fun z => (tgt.quotData.quotientTower w).limπ N
    (degreewiseCompletionComponent tgt.quotData
      (degreewiseCompletionCanonicalMap tgt.quotData z) w)) ?_
  refine (Finset.sum_eq_single m1 (fun m' _ hne => ?_)
    (fun h => absurd (Finset.mem_insert_self _ _) h)).trans ?_
  · refine (congrArg (· • _) ?_).trans (zero_smul ℂ _)
    dsimp only
    split_ifs with h
    · delta actualZBulkCurveMonomial
      dsimp only
      refine apply_zBulkSeriesCoefficient_subalgebra_coeff
        (T := TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses Z.over.hom)
          (energyOnEffectiveNumericalClasses Z.over.hom AZ))
        (M := effectiveNumericalCurveClasses Z.over.hom)
        (R := novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) AZ hAZ)
        (coeff := fun y m => y.coeff m)
        (pieces := _) (grading := _)
        (d := fun i => 2 - (e i : ℤ))
        (ε := fun i => (e i : ZMod 2))
        (hEven := _) (hParity := _)
        (m := m'.1.2)
        (w₀ := novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) m₀)
        (r := _) (hr := ?_) (h0 := TauCeti.NovikovSeries.coeff_zero _)
        (w := _) (I := _) (hI := _) (c := 0)
        (hc := fun hw hJ => ?_) (hc' := fun _ => rfl)
      · exact TauCeti.NovikovSeries.single_mem_gradeBy _ m₀ (1 : ℂ)
      · exact TauCeti.NovikovSeries.coeff_single_of_ne
          (fun hc => hne (index_eq_of_exponent_eq_zero m' _ hJ m₀ hc)) (1 : ℂ)
    · rfl
  · dsimp only [m1]
    simp only [Finsupp.single_zero, Finsupp.embDomain_zero, Finset.sum_empty, add_zero,
      Finset.map_empty]
    rw [dif_pos (fun i _ => by simp)]
    delta actualZBulkCurveMonomial
    dsimp only
    refine (congrArg (· • _) ?_).trans (one_smul ℂ _ |>.trans ?_)
    · refine apply_zBulkSeriesCoefficient_subalgebra_coeff
        (T := TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses Z.over.hom)
          (energyOnEffectiveNumericalClasses Z.over.hom AZ))
        (M := effectiveNumericalCurveClasses Z.over.hom)
        (R := novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) AZ hAZ)
        (coeff := fun y m => y.coeff m)
        (pieces := _) (grading := _)
        (d := fun i => 2 - (e i : ℤ))
        (ε := fun i => (e i : ZMod 2))
        (hEven := _) (hParity := _)
        (m := m₀)
        (w₀ := novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) m₀)
        (r := _) (hr := ?_) (h0 := TauCeti.NovikovSeries.coeff_zero _)
        (w := _) (I := _) (hI := _) (c := 1)
        (hc := fun _ _ => ?_) (hc' := ?_)
      · exact TauCeti.NovikovSeries.single_mem_gradeBy _ m₀ (1 : ℂ)
      · exact TauCeti.NovikovSeries.coeff_single_same m₀ (1 : ℂ)
      · intro h
        exact absurd ⟨by simp [CountableSuperPolynomialAlgebra.monomialBidegree], rfl⟩ h
    · have hsign : ∀ (β : Type) (dec : DecidableEq β) (fin : Fintype β) (sub : Subsingleton β)
          (σ : Equiv.Perm β), @Equiv.Perm.sign β dec fin σ = 1 := by
        intro β dec fin sub σ
        letI : DecidableEq β := dec
        letI : Fintype β := fin
        letI : Subsingleton β := sub
        rw [Subsingleton.elim σ 1, map_one]
      rw [hsign]
      · simp [Module.Basis.tensorProduct_apply, ExteriorAlgebra.basis_apply,
          MvPolynomial.coe_basisMonomials, Algebra.TensorProduct.one_def, Units.smul_def]
      · refine ⟨fun x y => Fin.ext ?_⟩
        have hx := x.isLt
        simp [Finset.card_empty] at hx

end HodgeAtoms
