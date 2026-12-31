module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.kronecker_evaluation_coefficient_compatibility_public.IsIntegralSingularCycle
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients

/-!
# Kronecker evaluation commutes with the coefficient map `ℚ → ℂ`

Singular cochains are Tau Ceti's (`TopCat.singularCochainComplex`, values in `ULift K`); the
value of a cochain on a singular simplex `σ` is its value on the unit chain of `σ`. The
coefficient map on cohomology in degree `k` is that of
`HodgeAtoms.rationalToComplexBettiCoefficients`, the change of coefficients
`HodgeAtoms.singularCoefficientChange` along `ℚ → ℂ`, which applies `ℚ → ℂ` to every value. An integral chain is a finitely supported
function `z` from singular simplices to `ℤ`; its coefficient extension to `ℚ` or `ℂ`
weights each simplex by the image of its coefficient, so the Kronecker evaluation of a
cocycle `φ` on it is `Σ_σ z σ * φ σ`.

The fundamental class `[Y]` has no landed Lean, so the integral cycle is a variable. The
statement holds for every integral cycle `z` of degree `2N` (in particular for every
integral cycle representing `[Y]`), for the complex points of every complex scheme `Y`
(in particular every smooth connected projective variety of dimension `N`), and for every
rational and complex cocycle representative of `γ` and `j_{2N} γ`.
-/

@[expose] public section

universe u

namespace HodgeAtoms

open Convexity CategoryTheory
open scoped BigOperators Simplicial


/-- Kronecker evaluation on an integral cycle commutes with the coefficient map. For a
complex scheme `Y`, an integral singular cycle `z` of degree `2N` on `Y(ℂ)`, a rational
cohomology class `γ` in degree `2N` with rational cocycle representative `x`, and a complex
cocycle representative `y` of the class `j_{2N} γ` (where `j` is the coefficient map of
`rationalToComplexBettiCoefficients`), the complex Kronecker evaluation of `y` on the coefficient
extension of `z` is the image in `ℂ` of the rational Kronecker evaluation of `x` on the
coefficient extension of `z`. The extensions of the integral chain are given by
`generalChainCoefficientChange` at `Int.castRingHom ℚ` and `Int.castRingHom ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.kronecker_evaluation_coefficient_compatibility"]
theorem kronecker_evaluation_coefficient_compatibility
    (Y : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))) (N : ℕ)
    (z : C(StdSimplex ℝ (Fin (2 * N + 1)), AlgebraicGeometry.ComplexPoint Y) →₀ ℤ)
    (hz : IsIntegralSingularCycle (AlgebraicGeometry.ComplexPoint Y) (2 * N) z) :
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let LQ := T.singularCochainComplex (ModuleCat.of ℚ (ULift ℚ)) ℚ (ModuleCat.of ℚ (ULift ℚ))
    let LC := T.singularCochainComplex (ModuleCat.of ℂ (ULift ℂ)) ℂ (ModuleCat.of ℂ (ULift ℂ))
    ∀ (γ : LQ.homology (2 * N)) (δ : LC.homology (2 * N))
      (x : LQ.cycles (2 * N)) (y : LC.cycles (2 * N)),
      LQ.homologyπ (2 * N) x = γ → LC.homologyπ (2 * N) y = δ →
      ((rationalToComplexBettiCoefficients T).1.2.1 (2 * N)).hom γ = δ →
      z.sum (fun σ m => (m : ℂ) *
        (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ (ULift ℂ))
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk (2 * N)))).symm σ) ≫
            (LC.iCycles (2 * N) y : ((TopCat.toSSet.obj T).chainComplex
              (ModuleCat.of ℂ (ULift ℂ))).X (2 * N) ⟶ ModuleCat.of ℂ (ULift ℂ))).hom
                (ULift.up 1)).down) =
      ((z.sum (fun σ m => (m : ℚ) *
        (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ (ULift ℚ))
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk (2 * N)))).symm σ) ≫
            (LQ.iCycles (2 * N) x : ((TopCat.toSSet.obj T).chainComplex
              (ModuleCat.of ℚ (ULift ℚ))).X (2 * N) ⟶ ModuleCat.of ℚ (ULift ℚ))).hom
                (ULift.up 1)).down) : ℚ) : ℂ) := by
  intro T LQ LC γ δ x y hx hy hj
  let _integralToQ := (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.1 T
  let _integralToC := (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.1 T
  let R := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
  have hgen : ∀ (S : ShortComplex (ModuleCat.{0} ℂ)),
      (S.map R).homologyπ ≫ (S.mapHomologyIso R).hom = (S.mapCyclesIso R).hom ≫ R.map S.homologyπ := by
    intro S
    have h1 : (S.mapHomologyIso R).hom = (S.homologyData.left.map R).homologyIso.hom ≫
        R.map S.homologyData.left.homologyIso.inv := by
      rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq S.homologyData.left]; rfl
    have h2 : (S.mapCyclesIso R).hom = (S.homologyData.left.map R).cyclesIso.hom ≫
        R.map S.homologyData.left.cyclesIso.inv := by
      rw [ShortComplex.LeftHomologyData.mapCyclesIso_eq S.homologyData.left]; rfl
    have h3 := (S.homologyData.left.map R).homologyπ_comp_homologyIso_hom
    have h4 := S.homologyData.left.π_comp_homologyIso_inv
    rw [h1, h2]
    erw [reassoc_of% h3]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    congr 1
    exact (R.map_comp _ _).symm.trans ((congrArg R.map h4).trans (R.map_comp _ _))
  rw [(rationalToComplexBettiCoefficients T).2.2.1 (2 * N)] at hj
  set P := singularCoefficientChange (algebraMap ℚ ℂ) T
  have hval := P.2.1
  have hjdef := P.2.2 (2 * N)
  rw [hjdef] at hj
  subst hx hy
  have hA : LQ.homologyπ (2 * N) ≫ P.1.2 (2 * N) =
      (HomologicalComplex.cyclesMap P.1.1 (2 * N) ≫ ((LC.sc (2 * N)).mapCyclesIso R).hom) ≫
        R.map ((LC.sc (2 * N)).homologyπ) := by
    rw [hjdef]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (eq_whisker
      (HomologicalComplex.homologyπ_naturality P.1.1 (2 * N)) _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (whisker_eq _ (hgen (LC.sc (2 * N)))).trans ?_
    exact (Category.assoc _ _ _).symm
  have hB : (HomologicalComplex.cyclesMap P.1.1 (2 * N) ≫ ((LC.sc (2 * N)).mapCyclesIso R).hom) ≫
        R.map ((LC.sc (2 * N)).iCycles) = LQ.iCycles (2 * N) ≫ P.1.1.f (2 * N) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (whisker_eq _
      (ShortComplex.mapCyclesIso_hom_iCycles (LC.sc (2 * N)) R)).trans ?_
    exact HomologicalComplex.cyclesMap_i P.1.1 (2 * N)
  have h1 := (congrArg (fun f => f.hom x) hA).symm.trans hj
  set c' : (LC.sc (2 * N)).cycles :=
    (HomologicalComplex.cyclesMap P.1.1 (2 * N) ≫ ((LC.sc (2 * N)).mapCyclesIso R).hom).hom x
    with hc'
  have h2 : (LC.sc (2 * N)).homologyπ.hom c' = (LC.sc (2 * N)).homologyπ.hom y := h1
  have hπι := ShortComplex.homology_π_ι (LC.sc (2 * N))
  have h3 : (LC.sc (2 * N)).pOpcycles.hom ((LC.sc (2 * N)).iCycles.hom c') =
      (LC.sc (2 * N)).pOpcycles.hom ((LC.sc (2 * N)).iCycles.hom y) := by
    have e1 := congrArg (fun f => f.hom c') hπι
    have e2 := congrArg (fun f => f.hom y) hπι
    exact e1.symm.trans ((congrArg (LC.sc (2 * N)).homologyι.hom h2).trans e2)
  rw [ShortComplex.moduleCat_pOpcycles_eq_iff] at h3
  obtain ⟨w, hw⟩ := h3
  have hic : (LC.sc (2 * N)).iCycles.hom c' = (P.1.1.f (2 * N)).hom (LQ.iCycles (2 * N) x) :=
    congrArg (fun f => f.hom x) hB
  rw [hic] at hw
  let Ev : (((TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℂ (ULift ℂ))).X (2 * N) ⟶
      ModuleCat.of ℂ (ULift ℂ)) → ℂ := fun g =>
    z.sum (fun σ m => (m : ℂ) *
      (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ (ULift ℂ))
        ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk (2 * N)))).symm σ) ≫ g).hom
          (ULift.up 1)).down)
  have hEv_sub : ∀ a b, Ev (a - b) = Ev a - Ev b := by
    intro a b
    simp only [Ev, Preadditive.comp_sub, ModuleCat.hom_sub, LinearMap.sub_apply, ULift.sub_down,
      mul_sub, Finsupp.sum_sub]
  have hEv_val : ∀ g, Ev ((P.1.1.f (2 * N)).hom g) =
      ((z.sum (fun σ m => (m : ℚ) *
        (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ (ULift ℚ))
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk (2 * N)))).symm σ) ≫ g).hom
            (ULift.up 1)).down) : ℚ) : ℂ) := by
    intro g
    simp only [Ev, Finsupp.sum]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    exact (hval _ g _).trans (eq_ratCast (algebraMap ℚ ℂ) _)
  let A : LC.X (2 * N) := (P.1.1.f (2 * N)).hom ((LQ.iCycles (2 * N)).hom x)
  let B : LC.X (2 * N) := (LC.sc (2 * N)).f.hom w
  have hy : (LC.iCycles (2 * N)).hom y = A - B := by
    have hw' : B = A - (LC.iCycles (2 * N)).hom y := hw
    rw [hw']
    exact (sub_sub_cancel A _).symm
  have hB0 : Ev B = 0 := by
    have key : ∀ i (v : LC.X i), Ev ((LC.d i (2 * N)).hom v) = 0 := by
      intro i v
      by_cases hi : i + 1 = 2 * N
      · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
        obtain rfl : i = 2 * m + 1 := by omega
        have hz' : (z.sum fun σ n => n • ∑ i : Fin (2 * m + 1 + 2), (-1 : ℤ) ^ i.val •
            Finsupp.single ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk (2 * m + 1))))
              ((TopCat.toSSet.obj T).δ i ((TopCat.toSSetObjEquiv T
                (.op (SimplexCategory.mk (2 * m + 1 + 1)))).symm σ))) (1 : ℤ)) = 0 := hz
        let v' : C(StdSimplex ℝ (Fin (2 * m + 1 + 1)), T) → ℂ := fun τ =>
          (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ (ULift ℂ))
            ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk (2 * m + 1)))).symm τ) ≫ v).hom
              (ULift.up 1)).down
        have hL := congrArg (Finsupp.linearCombination ℤ v') hz'
        simp only [map_finsuppSum, map_sum, map_zsmul, Finsupp.linearCombination_single,
          map_zero, one_smul] at hL
        refine Eq.trans ?_ hL
        simp only [Ev, Finsupp.sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [zsmul_eq_mul]
        congr 1
        have hd := SSet.ιChainComplex_d (TopCat.toSSet.obj T) (ModuleCat.of ℂ (ULift ℂ))
          (n := 2 * m + 1) ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk (2 * m + 1 + 1)))).symm σ)
        change ((((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ (ULift ℂ))
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk (2 * m + 1 + 1)))).symm σ) ≫
            ((TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℂ (ULift ℂ))).d (2 * m + 1 + 1) (2 * m + 1)) ≫ v).hom
              (ULift.up 1)).down = _
        rw [hd]
        erw [Preadditive.sum_comp]
        simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
        change ULift.moduleEquiv (R := ℂ) _ = _
        rw [map_sum]
        simp only [ULift.moduleEquiv_apply, v', Equiv.symm_apply_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        erw [Preadditive.zsmul_comp, ModuleCat.hom_zsmul, LinearMap.smul_apply]
        rfl
      · have h0 : LC.d i (2 * N) = 0 := LC.shape _ _ hi
        rw [h0]
        refine Finset.sum_eq_zero fun σ _ => ?_
        exact mul_zero _
    exact key _ w
  refine ((congrArg Ev hy).trans ((hEv_sub A B).trans ?_) : _)
  rw [hB0, sub_zero]
  exact hEv_val _

end HodgeAtoms
