module

public import HodgeAtoms.Nodes.«def».iritani.iritani_base_euler_series
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.gysin_orientation_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Classical DirectSum

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- At the first inverse Novikov power the Euler product is empty. Its
coefficient is the complex-oriented pushforward of the centre unit divided by z. -/
theorem iritaniBaseEulerSeries_coeff_one
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [hZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    [T2Space (ComplexPoint X.over)] [CompactSpace (ComplexPoint X.over)]
    [T2Space (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))]
    [CompactSpace (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))] :
    let Z := Over.mk (I.subschemeι ≫ X.over.hom)
    letI : SmoothOfRelativeDimension (n - r) Z.hom := hZ
    let orientedZ := complexChartTauOrientation (n - r) (ComplexPoint Z)
    letI := orientedZ.choose
    let orientedX := complexChartTauOrientation n (ComplexPoint X.over)
    letI := orientedX.choose
    let j : Z ⟶ X.over := Over.homMk I.subschemeι rfl
    let pushZ := bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
      (ComplexPoint Z) (ComplexPoint X.over) orientedZ.choose_spec.choose
      orientedX.choose_spec.choose (TopCat.ofHom (Point.continuousMap j))
      0 (2 * r) (by omega) (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z)))
    PowerSeries.coeff 1 (iritaniBaseEulerSeries X I n r hr hrn codimension) =
      LaurentPolynomial.C (DirectSum.of _ (2 * r) pushZ) * LaurentPolynomial.T (-1) := by
  let Z := Over.mk (I.subschemeι ≫ X.over.hom)
  let : SmoothOfRelativeDimension (n - r) Z.hom := hZ
  let j : Z ⟶ X.over := Over.homMk I.subschemeι rfl
  let D := ComplexPoint Z
  let Y := ComplexPoint X.over
  have hor := bettiOrientedGysinPushforward_eq_of_chartLocalClass (n - r) n D Y
    (TopCat.ofHom (Point.continuousMap j))
    (complexChartRealCharts (n - r) D) (complexChartTauOrientation (n - r) D).choose
    (complexChartRealCharts n Y) (complexChartTauOrientation n Y).choose
    (complexChartTauOrientationData (n - r) D) (complexChartTauOrientation (n - r) D).choose_spec.choose
    (complexChartTauOrientationData n Y) (complexChartTauOrientation n Y).choose_spec.choose
    (complexChartTauOrientationData_spec (n - r) D)
    (complexChartTauOrientation (n - r) D).choose_spec.choose_spec
    (complexChartTauOrientationData_spec n Y)
    (complexChartTauOrientation n Y).choose_spec.choose_spec
    (2 * r) (by omega) (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of D))
  dsimp only
  rw [iritaniBaseEulerSeries_def]
  simp only [PowerSeries.coeff_mk, one_ne_zero, ite_false, Nat.sub_self, List.range_zero,
    List.map_nil, List.prod_nil, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  rw [Finset.sum_eq_single 0]
  · simp only [Polynomial.coeff_one, ite_true, map_one, Nat.cast_zero, zero_sub]
    rw [one_ordinaryCohomologyRing D, Finset.sum_eq_single 0]
    · simp only [DirectSum.of_eq_same]
      let := complexChartRealCharts (n - r) D
      let := complexChartRealCharts n Y
      let push (m : ℕ) (hm : m = 2 * r) : OrdinaryCohomologyRing Y ℂ :=
        DirectSum.of _ m
          (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n) D Y
            (complexChartTauOrientationData (n - r) D) (complexChartTauOrientationData n Y)
            (TopCat.ofHom (Point.continuousMap j)) 0 m (by omega)
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of D)))
      have hdeg (m : ℕ) (hm : m = 2 * r) : push m hm = push (2 * r) rfl := by
        subst m
        rfl
      refine congrArg (fun x : OrdinaryCohomologyRing Y ℂ =>
        LaurentPolynomial.C x * LaurentPolynomial.T (-1)) ?_
      refine (hdeg _ (Nat.zero_add (2 * r))).trans ?_
      exact congrArg (DirectSum.of (fun q : ℕ =>
        ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type))
        (2 * r)) hor
    · intro k _ hk
      rw [DirectSum.of_eq_of_ne _ _ _ hk, map_zero, map_zero]
    · intro h
      rw [DFinsupp.notMem_support_iff.mp h, map_zero, map_zero]
  · intro k _ hk
    simp only [Polynomial.coeff_one, ite_eq_right hk, map_zero, DFinsupp.support_zero,
      Finset.sum_empty, zero_mul]
  · intro h
    simp only [Polynomial.notMem_support_iff.mp h, map_zero, DFinsupp.support_zero,
      Finset.sum_empty, zero_mul]

end HodgeAtoms
