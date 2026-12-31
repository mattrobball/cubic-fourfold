module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.trilinear_append
import HodgeAtoms.Blueprint.Attr

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- A trilinear map that agrees with the restricted correlator series on triples of basis vectors
agrees with the series on all classes. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_series_constr"]
theorem restrictedCorrelatorSeries_eq_of_basis
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1) (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (c : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) →ₗ[ℂ]
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) →ₗ[ℂ]
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) →ₗ[ℂ]
      TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A))
    (hc : ∀ a b k, c (e a) (e b) (e k) =
      restrictedCorrelatorSeries Y A hA s m φ (e a) (e b) (e k))
    (x y z : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :
    c x y z = restrictedCorrelatorSeries Y A hA s m φ x y z := by
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  refine TauCeti.NovikovSeries.ext fun d => MvPowerSeries.ext fun ex => ?_
  let co : TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A) →ₗ[ℂ] ℂ :=
    { toFun := fun f => MvPowerSeries.coeff ex (f.coeff d)
      map_add' := fun a b =>
        (congrArg (MvPowerSeries.coeff ex) (TauCeti.NovikovSeries.coeff_add a b d)).trans
          (map_add (MvPowerSeries.coeff ex) _ _)
      map_smul' := fun r a =>
        (congrArg (MvPowerSeries.coeff ex) (TauCeti.NovikovSeries.coeff_smul r a d)).trans
          (map_smul (MvPowerSeries.coeff ex) r _) }
  have hP : ∃ P : (⨁ n : ℕ, Singular.Cohomology ℂ T n) →ₗ[ℂ]
      (⨁ n : ℕ, Singular.Cohomology ℂ T n) →ₗ[ℂ]
      (⨁ n : ℕ, Singular.Cohomology ℂ T n) →ₗ[ℂ] ℂ,
      ∀ a b k, P a b k = co (restrictedCorrelatorSeries Y A hA s m φ a b k) := by
    let HC : ℕ → Type := fun r =>
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let vars : List {i : Fin (s + 1) // m < i.val} :=
      (Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)
    let unit : ⨁ r : ℕ, HC r := DirectSum.of HC 0 (T.singularCohomologyZeroOne (k := ℂ))
    let φH : Fin (s + 1) → ⨁ r : ℕ, HC r := fun j =>
      complexBettiToTauCeti T (restrictedBulkInsertion Y s φ j)
    let blocks : List (⨁ r : ℕ, HC r) :=
      List.replicate (ex none) unit ++
        vars.flatMap (fun i => List.replicate (ex (some i)) (φH i.val))
    refine (exists_trilinear_append (numericalPrimaryCorrelator Y (3 + blocks.length) d)
      (complexBettiToTauCeti T).toLinearMap blocks.get
      ((ex.prod fun _ n => n.factorial : ℕ) : ℂ)).imp fun P hP a b k => (hP a b k).trans ?_
    rfl
  obtain ⟨P, hP⟩ := hP
  have h3 (a b : Fin (L + 1)) (w) : co (c (e a) (e b) w) = P (e a) (e b) w := by
    rw [← e.sum_repr w]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrArg _ ((congrArg co (hc a b k)).trans (hP _ _ _).symm)
  have h2 (a : Fin (L + 1)) (v w) : co (c (e a) v w) = P (e a) v w := by
    rw [← e.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [h3]
  have h1 (u v w) : co (c u v w) = P u v w := by
    rw [← e.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [h2]
  exact (h1 x y z).trans (hP x y z)

end HodgeAtoms
