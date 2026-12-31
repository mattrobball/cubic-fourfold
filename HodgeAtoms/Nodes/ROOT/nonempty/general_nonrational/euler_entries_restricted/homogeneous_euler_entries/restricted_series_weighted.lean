module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.restricted_coefficient_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.fixed_class_polynomiality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The restricted product coefficient depends on the bulk classes only through those of index
greater than `m`. -/
theorem restrictedProductCoefficient_congr
    (Y : SmoothProjectiveComplexVariety) (s m : ℕ)
    (ψ ψ' : Fin (s + 1) → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (h : ∀ i : {i : Fin (s + 1) // m < i.val}, ψ i.1 = ψ' i.1)
    (δ : effectiveNumericalCurveClasses Y.structureMap)
    (α β γ : ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (ex : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) :
    restrictedProductCoefficient Y s m ψ δ α β γ ex =
      restrictedProductCoefficient Y s m ψ' δ α β γ ex := by
  let G : List (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) → ℂ := fun bs =>
    numericalPrimaryCorrelator Y (3 + bs.length) δ (Fin.append ![α, β, γ] bs.get) /
      ((ex.prod fun _ n => n.factorial : ℕ) : ℂ)
  have hfun : (fun i : {i : Fin (s + 1) // m < i.val} =>
      List.replicate (ex (some i)) (ψ i.val)) =
      fun i => List.replicate (ex (some i)) (ψ' i.val) :=
    funext fun i => by rw [h i]
  unfold restrictedProductCoefficient
  exact congrArg G (by simp only [hfun])

/-- A multivariate power series with finite support is the image of a polynomial. -/
theorem mvPowerSeries_mem_range_of_finite_support {I R : Type*} [CommSemiring R]
    (p : MvPowerSeries I R) (S : Finset (I →₀ ℕ))
    (h : ∀ ex, ex ∉ S → MvPowerSeries.coeff ex p = 0) :
    p ∈ Set.range (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial I R →+* MvPowerSeries I R) := by
  refine ⟨∑ ex ∈ S, MvPolynomial.monomial ex (MvPowerSeries.coeff ex p), ?_⟩
  ext ex
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' S ex]
  split_ifs with hex
  · rfl
  · exact (h ex hex).symm

/-- The coefficients of the restricted correlator series are the restricted product
coefficients of the transported classes. -/
theorem restrictedCorrelatorSeries_coeff
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (α β γ : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
    (δ : effectiveNumericalCurveClasses Y.structureMap)
    (ex : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) :
    MvPowerSeries.coeff ex ((restrictedCorrelatorSeries Y A hA s m φ α β γ).coeff δ) =
      restrictedProductCoefficient Y s m
        (fun j => complexBettiToTauCeti _ (restrictedBulkInsertion Y s φ j)) δ
        (complexBettiToTauCeti _ α) (complexBettiToTauCeti _ β) (complexBettiToTauCeti _ γ) ex :=
  rfl

/-- The restricted correlator of homogeneous classes has polynomial coefficients and is weighted
homogeneous of weight `a + b + c - 2 N`. -/
theorem restrictedCorrelatorSeries_weighted
    (Y : SmoothProjectiveComplexVariety) (N : ℕ) [SmoothOfRelativeDimension N Y.structureMap]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hψ : ∀ j, ∃ x, complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
      (restrictedBulkInsertion Y s φ j) = DirectSum.of
        (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg j) x)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (k : {i : Fin (s + 1) // m < i.val} → ℕ) (hk : ∀ r, deg r.1 = 2 * k r)
    (a b c : ℕ)
    (x : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) a)
    (y : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) b)
    (z : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) c) :
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
    letI : SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension N Y.structureMap)
    let S := restrictedCorrelatorSeries Y A hA s m φ (DirectSum.of _ a x) (DirectSum.of _ b y)
      (DirectSum.of _ c z)
    (∀ δ, S.coeff δ ∈ (MvPolynomial.coeToMvPowerSeries.ringHom :
      MvPolynomial (Option {i : Fin (s + 1) // m < i.val}) ℂ →+* _).range) ∧
    ∀ δ ex, MvPowerSeries.coeff ex (S.coeff δ) ≠ 0 →
      2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) N δ + 2 * (ex none : ℤ) +
        ∑ r, (2 - 2 * (k r : ℤ)) * (ex (some r) : ℤ) = (a : ℤ) + b + c - 2 * N := by
  intro Sx
  let T := TopCat.of (ComplexPoint Y.over)
  let toHC := complexBettiToTauCeti T
  have htoHC : ∀ (r : ℕ) (w : Singular.Cohomology ℂ T r),
      toHC (DirectSum.of _ r w) = DirectSum.of _ r ((complexBettiCompare T r).symm w) := by
    intro r w
    change DirectSum.congrLinearEquiv _ _ = _
    rw [DirectSum.coe_congrLinearEquiv]
    exact DirectSum.lmap_of _ _ _
  let ψ₀ : Fin (s + 1) → _ := fun j => toHC (restrictedBulkInsertion Y s φ j)
  have hcoeff : ∀ δ ex, MvPowerSeries.coeff ex (Sx.coeff δ) =
      restrictedProductCoefficient Y s m ψ₀ δ (toHC (DirectSum.of _ a x))
        (toHC (DirectSum.of _ b y)) (toHC (DirectSum.of _ c z)) ex := fun δ ex =>
    restrictedCorrelatorSeries_coeff Y A hA s m φ _ _ _ δ ex
  refine ⟨fun δ => ?_, fun δ ex hne => ?_⟩
  · let unitHC := DirectSum.of (fun r => ↥(T.singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 0 (T.singularCohomologyZeroOne (k := ℂ))
    let ψ' : Fin (s + 1) → _ := Function.update ψ₀ 0 unitHC
    let deg' : Fin (s + 1) → ℕ := Function.update deg 0 0
    have hne0 : ∀ i : Fin (s + 1), m < i.val → i ≠ 0 := by
      rintro i hi rfl
      simp at hi
    have hψ' : ∀ j, ∃ w, ψ' j = DirectSum.of _ (deg' j) w := by
      intro j
      by_cases hj : j = 0
      · subst hj
        have hd : deg' 0 = 0 := Function.update_self _ _ _
        rw [hd]
        exact ⟨T.singularCohomologyZeroOne (k := ℂ), Function.update_self _ _ _⟩
      · have hd : deg' j = deg j := Function.update_of_ne hj _ _
        rw [hd]
        obtain ⟨w, hw⟩ := hψ j
        exact ⟨w, (Function.update_of_ne hj _ _).trans hw⟩
    have hdeg' : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg' i = 2 * k := by
      intro i hi
      rw [show deg' i = deg i from Function.update_of_ne (hne0 i hi) _ _]
      exact hdeg i hi
    obtain ⟨F, hF⟩ := fixedClassPolynomiality Y s m hms ψ' deg' hψ'
      (Function.update_self _ _ _) hdeg'
      (toHC (DirectSum.of _ a x)) (toHC (DirectSum.of _ b y)) (toHC (DirectSum.of _ c z)) δ
    refine mvPowerSeries_mem_range_of_finite_support _ F fun ex hex => ?_
    rw [hcoeff, restrictedProductCoefficient_congr Y s m ψ₀ ψ'
      (fun i => (Function.update_of_ne (hne0 i.1 i.2) _ _).symm)]
    exact hF ex hex
  · have hψk : ∀ i : {i : Fin (s + 1) // m < i.val}, ∃ w, ψ₀ i.1 = DirectSum.of
        (fun r => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
        (2 * k i) w := by
      intro i
      rw [← hk i]
      exact hψ i.1
    rw [hcoeff, htoHC, htoHC, htoHC] at hne
    exact restrictedProductCoefficient_weight Y N s m ψ₀ k hψk δ a b c _ _ _ ex hne

end HodgeAtoms
