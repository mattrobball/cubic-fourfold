module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ample_degree_represented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
public import HodgeAtoms.Nodes.def.iritani.stationary_factorization.solution_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Ring

/-!
# Geometric inputs for the divisor step of `ordinary_fs_unitarity_nonzero`

Supplies the hypotheses of `fsUnit_divisor_step` for the genus-zero ordinary fundamental
solution of a smooth projective complex variety `Y` with an ample invertible sheaf `Ay`:
the first-Chern degree functional `ordinaryFSUnitarity_c1Degree` on effective numerical
curve classes, its nonvanishing on nonzero classes, and the divisor equation
`ordinaryFSUnitarity_hdiv` at zero bulk monomial, obtained by specializing
`genusZeroFundamentalSolution_divisor_of_cor` at `m = 0`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical DirectSum

namespace HodgeAtoms

/-- The first-Chern degree functional on effective numerical curve classes of `Y`, viewed
as a complex number: the cast to `ℂ` of `degreeOnNumericalQuotient Y.structureMap Ay`
applied to the class of the curve in the numerical quotient. -/
noncomputable def ordinaryFSUnitarity_c1Degree
    (Y : SmoothProjectiveComplexVariety)
    (Ay : InvertibleSheaf Y.scheme) :
    effectiveNumericalCurveClasses Y.structureMap →+ ℂ := by
  exact (Int.castAddHom ℂ).comp
    ((degreeOnNumericalQuotient Y.structureMap Ay).comp
      (effectiveNumericalCurveClasses Y.structureMap).subtype)

/-- Evaluating the first-Chern degree functional on an effective numerical curve class. -/
theorem ordinaryFSUnitarity_c1Degree_apply
    (Y : SmoothProjectiveComplexVariety)
    (Ay : InvertibleSheaf Y.scheme)
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    ordinaryFSUnitarity_c1Degree Y Ay d =
      ((degreeOnNumericalQuotient Y.structureMap Ay d.1 : ℤ) : ℂ) := by
  rw [ordinaryFSUnitarity_c1Degree.eq_def]
  rfl

/-- The complex first Chern class of `Ay`, read through the coefficient map from rational
cohomology into the total complex cohomology ring, as a homogeneous degree-two class. -/
noncomputable def ordinaryFSUnitarity_c1Class
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
    (Ay : InvertibleSheaf Y.scheme) :
    OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ := by
  exact DirectSum.of
    (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2
    (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) 2
      ((integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
          (algebraicLineBundleFirstChernClass Y.over
            (TopologicalSpace.dim Y.over.left) Ay))))

/-- The pairing from `numericalPairing`, evaluated on the first Chern class of an ample
line bundle `Ay`, equals the first-Chern degree functional. -/
theorem ordinaryFSUnitarity_numPair_c1
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
    (Ay : InvertibleSheaf Y.scheme)
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2
        (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) 2
          ((integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
              (algebraicLineBundleFirstChernClass Y.over
                (TopologicalSpace.dim Y.over.left) Ay))))
      d.1 = ordinaryFSUnitarity_c1Degree Y Ay d := by
  classical
  letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  have hSep : Scheme.IsSeparated Y.over.left := ⟨by
    have h_eq : Limits.terminal.from Y.over.left =
        Y.over.hom ≫ Limits.terminal.from (Spec (.of ℂ)) := Subsingleton.elim _ _
    rw [h_eq]
    infer_instance⟩
  obtain ⟨Z, hZ⟩ := QuotientAddGroup.mk'_surjective _ d.1
  have hp := (Classical.choose_spec
    (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2).2.1 Ay Z
  have hcc := rationalFirstChern_eq_of_constantDimension Y.over
    (TopologicalSpace.dim Y.over.left) hSep Ay
  have hdeg : degreeOnNumericalQuotient Y.structureMap Ay d.1 =
      oneCyclePairing Y.structureMap Ay Z := by
    rw [← hZ]
    exact degreeOnNumericalQuotient_mk Y.structureMap Ay Z
  rw [ordinaryFSUnitarity_c1Degree_apply, hdeg, ← hcc, ← hZ]
  exact hp

/-- The first-Chern degree functional is nonzero on every nonzero effective numerical curve
class. -/
theorem ordinaryFSUnitarity_c1Degree_ne_zero
    (Y : SmoothProjectiveComplexVariety)
    (Ay : InvertibleSheaf Y.scheme) (hAy : IsAmple Y.scheme Ay)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0) :
    ordinaryFSUnitarity_c1Degree Y Ay d ≠ 0 := by
  rw [ordinaryFSUnitarity_c1Degree_apply, Int.cast_ne_zero]
  exact degreeOnNumericalQuotient_ne_zero Y Ay hAy d hd

/-- The first Chern class is self-adjoint with respect to the pairing from
`OrdinaryFundamentalSolutionInputs`: left multiplication by the first Chern class is
self-adjoint. -/
theorem ordinaryFSUnitarity_c1Class_central
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
    (BY : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (corY : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y BY corY)
    (Ay : InvertibleSheaf Y.scheme)
    (u v : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    BY (ordinaryFSUnitarity_c1Class Y Ay * u) v =
      BY u (ordinaryFSUnitarity_c1Class Y Ay * v) := by
  rw [ordinaryFSUnitarity_c1Class.eq_def]
  exact ordinaryPairing_even_mul_left Y BY corY hIn (q := 2) even_two _ u v

/-- The left multiplication by the first Chern class, as a linear map, is self-adjoint with
respect to the bilinear form underlying the pairing from `OrdinaryFundamentalSolutionInputs`. -/
theorem ordinaryFSUnitarity_hX
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
    (BY : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (corY : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y BY corY)
    (Ay : InvertibleSheaf Y.scheme)
    (u v : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    BY.toLinearMap (LinearMap.mulLeft ℂ (ordinaryFSUnitarity_c1Class Y Ay) u) v =
      BY.toLinearMap u (LinearMap.mulLeft ℂ (ordinaryFSUnitarity_c1Class Y Ay) v) := by
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply]
  exact ordinaryFSUnitarity_c1Class_central Y BY corY hIn Ay u v

/-- The coefficient vector `fun i => b.repr (ordinaryFSUnitarity_c1Class Y Ay) i` is supported
on the even-degree basis indices. -/
theorem ordinaryFSUnitarity_repr_even
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (odd : Fin N → Bool) (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (Ay : InvertibleSheaf Y.scheme)
    (i : Fin N) :
    b.repr (ordinaryFSUnitarity_c1Class Y Ay) i ≠ 0 → odd i = false := by
  intro hxi
  have hdegi2 : deg i = 2 := by
    by_contra hd2
    have hzero : b.repr (ordinaryFSUnitarity_c1Class Y Ay) i = 0 := by
      rw [ordinaryFSUnitarity_c1Class.eq_def]
      exact basis_coord_eq_zero_of_deg_ne b deg hb _ 2
        ⟨rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) 2
          ((integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
              (algebraicLineBundleFirstChernClass Y.over
                (TopologicalSpace.dim Y.over.left) Ay))), rfl⟩ i hd2
    exact hxi hzero
  rw [hodd i, hdegi2]
  rfl

/-- The genus-zero fundamental solution at inverse-loop power `0` vanishes except at the
identity term `(d, m) = (0, 0)`, where it is the input class. -/
theorem ordinaryFSUnitarity_hM0
    (Y : SmoothProjectiveComplexVariety)
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (odd : Fin N → Bool)
    (BY : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (corY : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (a : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (m : Fin N →₀ ℕ) :
    genusZeroFundamentalSolution BY (fun i => b i) odd corY (b a) (odd a) d m 0 =
      if d = 0 ∧ m = 0 then b a else 0 :=
  genusZeroFundamentalSolution_zero BY (fun i => b i) odd corY (b a) (odd a) d m

/-- The divisor equation for the genus-zero fundamental solution at zero bulk monomial:
inserting the first Chern class of `Ay` at one of the bulk markings multiplies the
zero-bulk-bulk coefficient by the first-Chern degree functional and adds the cup-product
term with the coefficient of `M a d 0 j`. -/
theorem ordinaryFSUnitarity_hdiv
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (BY : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (corY : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y BY corY)
    (Ay : InvertibleSheaf Y.scheme) (hAy : IsAmple Y.scheme Ay)
    (a : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (j : ℕ) :
    ∑ i : Fin N, b.repr (ordinaryFSUnitarity_c1Class Y Ay) i •
        genusZeroFundamentalSolution BY (fun i => b i) odd corY (b a) (odd a)
          d (Finsupp.single i 1) (j + 1) =
      ordinaryFSUnitarity_c1Degree Y Ay d •
          genusZeroFundamentalSolution BY (fun i => b i) odd corY (b a) (odd a) d 0 (j + 1) +
        LinearMap.mulLeft ℂ (ordinaryFSUnitarity_c1Class Y Ay)
          (genusZeroFundamentalSolution BY (fun i => b i) odd corY (b a) (odd a) d 0 j) := by
  classical
  letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  letI : LocallyOfFiniteType (CategoryTheory.Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  let ωY : AmpleRealDivisorClass Y.scheme :=
    ⟨1, one_pos, fun _ => Ay, fun _ => hAy, fun _ => 1, fun _ => one_pos⟩
  have hString := ordinaryCor_string Y BY corY hIn
  have hZero : (∀ (u v y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        corY 0 0 [u, v] y = BY (u * v) y) ∧
      (∀ (k : ℕ) (u v y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        corY 0 (k + 1) [u, v] y = 0) :=
    ⟨ordinaryCor_zero_three_zero Y BY corY hIn, ordinaryCor_zero_three_succ Y BY corY hIn⟩
  have hCentral : ∀ (u v : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      BY (ordinaryFSUnitarity_c1Class Y Ay * u) v = BY u (ordinaryFSUnitarity_c1Class Y Ay * v) :=
    fun u v => ordinaryFSUnitarity_c1Class_central Y BY corY hIn Ay u v
  have hDivisor : ∀ (d' : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
      (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
      d' ≠ 0 ∨ 2 ≤ xs.length →
      ∀ y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
        corY d' k (ordinaryFSUnitarity_c1Class Y Ay :: xs) y =
          ordinaryFSUnitarity_c1Degree Y Ay d' * corY d' k xs y +
            (if k = 0 then 0
             else corY d' (k - 1) xs (ordinaryFSUnitarity_c1Class Y Ay * y)) := by
    intro d' k xs hst y
    rw [ordinaryFSUnitarity_c1Class.eq_def]
    have h := ordinaryCor_divisor Y BY corY hIn d' k
      (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) 2
        ((integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
            (algebraicLineBundleFirstChernClass Y.over
              (TopologicalSpace.dim Y.over.left) Ay)))) xs hst y
    rw [h, ordinaryFSUnitarity_numPair_c1 Y Ay d']
  have hdiv' := genusZeroFundamentalSolution_divisor_of_cor Y b deg odd hodd hb BY corY hIn ωY
    (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) 2
      ((integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
          (algebraicLineBundleFirstChernClass Y.over
            (TopologicalSpace.dim Y.over.left) Ay))))
    (fun d' => ordinaryFSUnitarity_c1Degree Y Ay d') hString hDivisor hZero hCentral a d 0 j
  have hfl : ∀ i : Fin N,
      ((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i 0 : ℤ) : ℂ) = 1 :=
    fun i => by rw [fourierLeftBulkCoefficient_zero, Int.cast_one]
  have hterm : ∀ i : Fin N,
      b.repr (DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2
          (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) 2
            ((integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
              ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
                (algebraicLineBundleFirstChernClass Y.over
                  (TopologicalSpace.dim Y.over.left) Ay))))) i •
        (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i 0 : ℤ) : ℂ) •
          genusZeroFundamentalSolution BY (fun i => b i) odd corY (b a) (odd a)
            d (0 + Finsupp.single i 1) (j + 1)) =
        b.repr (ordinaryFSUnitarity_c1Class Y Ay) i •
          genusZeroFundamentalSolution BY (fun i => b i) odd corY (b a) (odd a)
            d (Finsupp.single i 1) (j + 1) := by
    intro i
    rw [hfl i, one_smul, zero_add]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i)] at hdiv'
  rw [ordinaryFSUnitarity_c1Class.eq_def, LinearMap.mulLeft_apply]
  exact hdiv'

end HodgeAtoms
