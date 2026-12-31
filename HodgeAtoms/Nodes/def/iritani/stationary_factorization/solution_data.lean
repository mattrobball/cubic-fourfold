module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_degree
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_relations
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

/-- The left Fourier coefficient at the trivial monomial is one. -/
theorem fourierLeftBulkCoefficient_zero {J : Type*} [LinearOrder J] (degree : J → ℤ) (j : J) :
    fourierLeftBulkCoefficient degree j 0 = 1 := by
  rw [fourierLeftBulkCoefficient_of_not_repeated, Finsupp.sum_zero_index, ite_self, pow_zero,
    one_mul, Finsupp.zero_apply, Nat.cast_zero, zero_add]
  rintro ⟨i, -, hi⟩
  rw [Finsupp.zero_apply, zero_add, Finsupp.single_apply] at hi
  split_ifs at hi <;> omega

variable (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]

local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
set_option quotPrecheck false in
local notation "Hc" => integerDegreePart ℂ
  (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))

variable {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of
        (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg t) x)
    (B : (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ≃ₗ[ℂ] Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)

include hb hIn in
/-- The solution at the unit is `b i / z` to first order in the coordinate of `b i`. -/
theorem basisSolution_unit_single (u : Fin N) (hu : b u = 1) (hdu : deg u = 0) (i : Fin N) (j : ℕ) :
    basisSolution Y B cor b deg u (0, Finsupp.single i 1) j = if j = 1 then b i else 0 := by
  obtain - | k := j
  · rw [basisSolution_zero, ite_eq_right, ite_eq_right Nat.zero_ne_one]
    rintro ⟨-, h⟩
    exact Finsupp.single_ne_zero.mpr one_ne_zero h
  · have h := basisSolution_unit_derivative Y b deg hb B cor hIn u hu hdu i 0 0 k
      fun _ _ => Nat.zero_le _
    dsimp only at h
    rw [fourierLeftBulkCoefficient_zero, Int.cast_one, one_smul, zero_add] at h
    rw [h, basisSolution_zero_zero]
    by_cases hk : k = 0
    · rw [ite_eq_left hk, ite_eq_left (by omega)]
    · rw [ite_eq_right hk, ite_eq_right (by omega)]

variable {L J : Type} [AddCommGroup L] [LinearOrder J] (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)

include hb hIn in
/-- The fundamental solution of a smooth projective variety satisfies the conditions under which
`M(τ)v` can be solved for `τ` and `v`, for a homogeneous basis which contains the unit. -/
theorem solutionData_basisSolution (u : Fin N) (hu : b u = 1) (hdu : deg u = 0)
    (wt rk : L × (J →₀ ℕ) →+ ℤ) (hrk : ∀ g ∈ A, g ≠ 0 → 0 < rk g)
    (hexp0 : exponent 0 = 0) (hchar0 : character 0 = 1)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A) (hexpne : ∀ d, d ≠ 0 → exponent d ≠ 0)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hwt : ∀ d, wt (exponent d, 0) = 2 * numericalTangentFirstChernDegree (k := Complex)
      (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d) :
    SolutionData (familyTwist theta A hA) Hc wt rk
      (novikovSeries theta A hA exponent character) (basisSolution Y B cor b deg) b
      (fun i => (deg i : ℤ)) (fun d => 2 * numericalTangentFirstChernDegree (k := Complex)
        (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d) where
  rk_pos g hg h0 := hrk g ((familyTwist_mem_K theta A hA g).mp hg) h0
  E_zero := by
    rw [novikovSeries_def, hexp0, hchar0]
    exact familySeries_one theta A hA
  E_pos d hd g hg := by
    rw [novikovSeries_coeff_ne_zero theta A hA exponent character d g hg]
    exact hrk _ (hexpMem d) fun h => hexpne d hd (congrArg Prod.fst h)
  E_finite g := by
    refine (hexpFibFinite g.1).subset fun d hd => ?_
    exact (congrArg Prod.fst (novikovSeries_coeff_ne_zero theta A hA exponent character d g hd)).symm
  E_weight d g hg := by
    rw [novikovSeries_coeff_ne_zero theta A hA exponent character d g hg]
    exact hwt d
  S_zero t j := basisSolution_zero_zero Y b deg B cor t j
  S_unit i j := by
    rw [Finset.sum_eq_single u, ← hu, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
    · exact basisSolution_unit_single Y b deg hb B cor hIn u hu hdu i j
    · intro t _ ht
      rw [← hu, Module.Basis.repr_self, Finsupp.single_eq_of_ne ht, zero_smul]
    · exact fun h => absurd (Finset.mem_univ u) h
  S_mem t d P j := basisSolution_mem Y B cor hIn b deg hb t d P j
  b_mem i := by
    obtain ⟨x, hx⟩ := hb i
    rw [hx]
    exact of_mem_integerDegreePart (R := ℂ) (V := fun k : ℕ => ↥((TopCat.of
      (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (deg i) x
  repr_deg a h hh i hi :=
    mem_integerDegreePart.mp hh (deg i) (bulkRepr_ne_zero_component_ne_zero Y b deg hb h i hi)

end HodgeAtoms
