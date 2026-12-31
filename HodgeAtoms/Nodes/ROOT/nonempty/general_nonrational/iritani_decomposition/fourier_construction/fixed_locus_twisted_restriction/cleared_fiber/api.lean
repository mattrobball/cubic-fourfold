module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stage_values
import all HodgeAtoms.Nodes.change.geometric_borel_descendant_value
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.comp.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

public import Mathlib.Algebra.Polynomial.Laurent
public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj
namespace HodgeAtoms
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A product in degree j only depends on the right factor through degree j. -/
theorem bigJFixed_low_mul {X : Type} [TopologicalSpace X]
    (x y z : OrdinaryCohomologyRing X ℂ) (j : ℕ) (h : ∀ i ≤ j, y i = z i) :
    (x * y) j = (x * z) j := by
  classical
  apply sub_eq_zero.mp
  rw [← DFinsupp.sub_apply]
  erw [← mul_sub x y z, DirectSum.mul_eq_sum_support_ghas_mul (a := x) (a' := y - z),
    DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have hn := DFinsupp.mem_support_iff.mp (Finset.mem_product.mp hij).2
  have hj : j < ij.2 := by
    by_contra! hle
    exact hn (by rw [DFinsupp.sub_apply, h _ hle, sub_self])
  exact DirectSum.of_eq_of_ne (ij.1 + ij.2) j _ (by omega)

/-- Compare Laurent component sums to a geometric descendant after clearing
a common power. Each homology class may have its own denominator bound. -/
theorem bigJFixed_cleared_fiber_sum (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ)
    (p : Polynomial ℂ) (hp : IsGeometricBorelDescendantValue Y n d v a p)
    (u : representedStableMapNumericalFiber Y d → LaurentPolynomial ℂ)
    (hu : ∀ (c : representedStableMapNumericalFiber Y d), ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ∃ q : Polynomial ℂ, Polynomial.toLaurent q = LaurentPolynomial.T r * u c ∧
      ∀ (j : ℕ), ∃ N, ∀ s : ℕ, N ≤ s →
      ∀ A : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
      IsGeometricStableMapBorelStage Y n c.val.2 s A →
      (borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) q)) j =
        (borelStageRestriction PUnit.{1} s
          (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ r)) *
          cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
          (fun _ => d) (fun _ => True) (by intro u; simp) (A.reindex Subtype.val)
          (fun l => borelStageRestriction (ComplexPoint Y.over) s (v l)) a)) j) :
    Polynomial.toLaurent p = ∑ c, u c := by
  classical
  choose R hR using hu
  let r := Finset.univ.sup R
  choose q heq hq using fun c => hR c r (Finset.le_sup (Finset.mem_univ c))
  suffices Polynomial.X ^ r * p = ∑ c, q c by
    apply (LaurentPolynomial.isUnit_T (R := ℂ) r).mul_right_inj.mp
    rw [← Polynomial.toLaurent_X_pow, ← map_mul, this, map_sum, Finset.mul_sum,
      Polynomial.toLaurent_X_pow]
    exact Finset.sum_congr rfl fun c _ => heq c
  obtain ⟨⟨st,mk,co,he⟩,_⟩ := hp
  apply borelLambda_aeval_punit_injective
  rw [map_mul, he]
  apply DFinsupp.ext
  intro j
  choose N hN using fun c => hq c j
  let s := Finset.univ.sup N + j + 1
  have hj : j < s := by dsimp [s]; omega
  have hinj : Function.Injective (borelStageComponent PUnit.{1} s j) := by
    rw [borelStageComponent_of_lt (not_le.mpr hj)]
    exact LinearEquiv.injective _
  apply hinj
  rw [← borelStageRestriction_apply, ← borelStageRestriction_apply, borelStageRestriction_mul]
  let w : OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ := borelStageRestriction PUnit.{1} s
    (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ r))
  refine (bigJFixed_low_mul w _ _ j (fun i hi =>
    borelStageRestriction_geometricBorelDescendantIntegral Y n d v a st mk co s i
      (hi.trans hj.le))).trans ?_
  rw [finiteBorelDescendantCoefficient_eq_sum_singleton_reindex, map_sum]
  erw [Finset.mul_sum,
    map_sum, map_sum, DFinsupp.finsetSum_apply, DFinsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hb : N c ≤ Finset.univ.sup N := Finset.le_sup hc
  simpa only [FiniteBorelDescendantStage.reindex_reindex] using
    (hN c s (hb.trans ((Nat.le_add_right _ j).trans (Nat.le_succ _))) _ (mk s c)).symm

end HodgeAtoms
