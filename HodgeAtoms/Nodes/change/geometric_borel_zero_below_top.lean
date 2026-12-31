module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.geometric_borel_zero_last
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.integral_degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.linear_term

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- In class zero a last-mark descendant vanishes if the cotangent power
is smaller than the dimension of the moduli of marked curves. -/
@[blueprint "geometric_borel_zero_below_top"]
theorem geometricBorel_zero_below_top
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {N : ℕ} :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) H) (one : Fin N) (deg : Fin N → ℕ),
      b one = 1 → (∀ i q, q ≠ deg i → (b i) q = 0) →
      ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
          Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs Y B cor →
        ∀ (k : ℕ) (xs : List H), k + 2 < xs.length → cor 0 k xs = 0 := by
  classical
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b one deg h1 hd B cor hg k xs hk
  have hb (i : Fin N) (q : ℕ) (h : (b i) q ≠ 0) : q = deg i :=
    Classical.byContradiction fun hn => h (hd i q hn)
  have hu (q : ℕ) (h : (1 : H) q ≠ 0) : q = 0 := by
    rw [← h1] at h
    exact (hb one q h).trans (borelFrame_unit_degree_eq_zero _ b one deg h1 hd)
  have bound (i : Fin N) : deg i ≤ 2 * TopologicalSpace.dim Y.over.left := by
    by_contra hi
    have hz (j : Fin N) : Polynomial.constantCoeff (B (b j) (b i)) = 0 := by
      rw [Polynomial.constantCoeff_apply]
      by_contra hn
      have eq := integral_coeff_eq Y 3 0 ![b j, b i, (1 : H)] ![deg j, deg i, 0]
        (fun _ => 0) _ (hg.1 (b j) (b i)) (by
          intro t q
          fin_cases t
          · exact hb j q
          · exact hb i q
          · exact hu q) 0 hn
      simp [Fin.sum_univ_succ] at eq
      change ¬ deg i ≤ 2 * TopologicalSpace.dim Y.scheme at hi
      omega
    obtain ⟨z, hz'⟩ := B.surjective (b.coord i)
    have hc : Polynomial.constantCoeff (B z (b i)) = 0 := by
      rw [← b.sum_repr z, map_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, hz, mul_zero]
    rw [hz', Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same, map_one] at hc
    exact one_ne_zero hc
  let n := xs.length
  let a : Fin (n + 1) → ℕ := fun i => if i.val = n then k else 0
  let v (y : H) : Fin (n + 1) → H := fun i => if i.val = n then y else 1
  have geom := geometricBorel_zero_last Y B cor hg k n
  let u := List.replicate n (1 : H)
  have gu (y : H) : IsGeometricBorelDescendantValue Y (n + 1) 0 (v y) a (cor 0 k u y) := by
    have h := geom u (List.length_replicate ..) y
    simpa only [u, List.prod_replicate, one_pow, one_mul] using h
  have vanish : cor 0 k u = 0 := by
    apply b.ext
    intro i
    change cor 0 k u (b i) = 0
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro r
    rw [Polynomial.coeff_zero]
    by_contra hr
    let e : Fin (n + 1) → ℕ := fun j => if j.val = n then deg i else 0
    have eq := integral_coeff_eq Y _ 0 (v (b i)) e a _ (gu (b i)) (by
      intro j q
      by_cases hj : j.val = n
      · simpa only [v, e, ite_eq_left hj] using hb i q
      · simpa only [v, e, ite_eq_right hj] using hu q) r hr
    have hs : (∑ j, ((e j : ℤ) + 2 * (a j : ℤ))) = (deg i : ℤ) + 2 * k := by
      rw [Fin.sum_univ_castSucc]
      have hz : (∑ j : Fin n, ((e j.castSucc : ℤ) + 2 * (a j.castSucc : ℤ))) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        simp [e, a, j.isLt.ne]
      rw [hz]
      simp [e, a]
    rw [hs, map_zero] at eq
    have hi := bound i
    change k + 2 < n at hk
    omega
  apply LinearMap.ext
  intro y
  have inj := lambdaInjective (ComplexPoint Y.over) ⟨N, b, one, h1⟩
  have eq := geometricBorelDescendantValue_unique Y inj _ 0 _ a _ _
    (geom xs rfl y) (gu (xs.prod * y))
  rw [vanish] at eq
  exact eq

end HodgeAtoms
