module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
public import TauCeti.Data.Finsupp.Interval
public import Mathlib.Data.Finset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.divisor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_coeffs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_ops
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.correlator_comparison

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

variable
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))

local notation "J" => Fin (L + 1)
local notation "H" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "D" => (effectiveNumericalCurveClasses Y.structureMap : Type)
attribute [local irreducible] novikovRing zBulkSeriesRing quantumProduct quantumDModule actualZBulkSeriesRing

/-- In the ordinary quantum D-module the divisor acts on coefficient vectors
by the signed convolution with the ordinary product columns. -/
theorem qdmCoefficients_divisor [Finset.HasAntidiagonal D]
    (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H)
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (ξ : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (d : D) (m : J →₀ ℕ) :
    let Q := quantumDModule Y A hA L φ deg hφ hunit
    let S := Q.1
    have hT : S = actualZBulkSeriesRing Y A hA L φ deg hφ hunit :=
      (actualZBulkSeriesRing_eq_quantumDModule_fst Y A hA L φ deg hφ hunit).symm
    let g := novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left)
    let dτ : J → ℤ := fun i => 2 - (deg i : ℤ)
    let coeffs (f : J → S) (d : effectiveNumericalCurveClasses Y.structureMap)
        (m : J →₀ ℕ) : (J × ℕ) →₀ ℂ :=
      if TauCeti.OddSquarefree (fun i => (deg i : ZMod 2)) m then
        ∑ j : J,
          let fj : actualZBulkSeriesRing Y A hA L φ deg hφ hunit := hT ▸ f j
          ∑ w ∈ actualZBulkSeriesRingWeights Y A hA L φ deg hφ hunit fj,
            let diff : ℤ := w - g d - Finsupp.weight dτ m
            if 0 ≤ diff ∧ diff % 2 = 0 then
              let k' : ℕ := (diff / 2).toNat
              let evenM : {i : J // Even (deg i)} →₀ ℕ :=
                Finsupp.ofSupportFinite (fun i => m i.1)
                  (Set.finite_univ.subset (Set.subset_univ _))
              let oddS : Finset {i : J // Odd (deg i)} :=
                Finset.univ.filter (fun i => m i.1 ≠ 0)
              Finsupp.single (j, k')
                (actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit w
                  ((k', d), (evenM, oddS)) fj)
            else 0
      else 0
    let e := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
    let b := (quantumPoincareBasis Y φ).1.map e
    let odd := fun t => decide (deg t % 2 = 1)
    let M (o : J) (u : D) (v : J →₀ ℕ) :=
      b.repr (∑ i : J, b.repr (DirectSum.of _ 2 ξ) i •
        bulkProdOrd Y b odd B cor (b i) (odd i) (b o) u v)
    let act := Q.2.1 (quantumDModuleDegreeTwoLift Y A hA L φ deg hφ hunit ξ)
    (∀ o, coeffs (act (Pi.single o 1)) d m = (M o d m).mapDomain (fun l => (l, 0))) ∧
    (TauCeti.OddSquarefree (fun t => (deg t : ZMod 2)) m → ∀ f : J → S,
      coeffs (act f) d m =
        ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal m,
          bulkKoszulSign (fun t => if decide (Odd (deg t)) then 1 else 0)
            ((v.1.toMultiset.sort ++ v.2.toMultiset.sort).get) •
            (coeffs f u.1 v.1).sum (fun t c =>
              (M t.1 u.2 v.2).sum fun l a => Finsupp.single (l, t.2) (c * a))) := by
  intro Q S hT g dτ coeffs e b odd M act
  let R := actualZBulkSeriesRing Y A hA L φ deg hφ hunit
  let castR : S → R := fun x => Eq.rec (motive := fun (U : RingCat) _ => (U : Type)) x hT
  let K (j l : J) := castR (act (Pi.single j 1) l)
  let label (k : ℕ) (u : D) (v : J →₀ ℕ) :=
    ((k, u), (Finsupp.ofSupportFinite (fun i : {i : J // Even (deg i)} => v i.1)
      (Set.finite_univ.subset (Set.subset_univ _)),
      Finset.univ.filter (fun i : {i : J // Odd (deg i)} => v i.1 ≠ 0)))
  let C (k : ℕ) (u : D) (v : J →₀ ℕ) : R →+ ℂ :=
    AddMonoidHom.mk' (actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit
      (2 * (k : ℤ) + g u + Finsupp.weight dτ v) (label k u v))
      (actualZBulkSignedNovikovCoefficient_add Y A hA L φ deg hφ hunit _ _)
  let par := fun t => (deg t : ZMod 2)
  have col (o l : J) (k : ℕ) (u : D) (v : J →₀ ℕ) (hv : TauCeti.OddSquarefree par v) :
      C k u v (K o l) = if k = 0 then M o u v l else 0 := by
    have h := quantumDModule_divisor_signed Y A hA L φ deg hφ hunit B cor hIn ξ o l k u v hv
    dsimp only at h
    rw [← add_assoc (2 * (k : ℤ))] at h
    exact h
  have eval (f : J → S) (u : D) (v : J →₀ ℕ) (hv : TauCeti.OddSquarefree par v)
      (l : J) (k : ℕ) : coeffs f u v (l, k) = C k u v (castR (f l)) :=
    qdmCoefficients_apply Y A hA L φ deg hφ hunit S hT f u v l k hv
  constructor
  · intro o
    by_cases hm : TauCeti.OddSquarefree par m
    · ext ⟨l,k⟩
      rw [eval _ _ _ hm]
      change C k d m (K o l) = _
      rw [col o l k d m hm]
      split
      · rename_i hk
        subst k
        exact (Finsupp.mapDomain_apply_of_injective
          (f := fun i : J => (i, (0 : ℕ))) (fun _ _ h => congrArg Prod.fst h) (M o d m) l).symm
      · rename_i hk
        symm
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨a, ha⟩
        exact hk (congrArg Prod.snd ha).symm
    · have hn : ¬ ∀ t, Odd (deg t) → m t ≤ 1 :=
        fun h => hm (TauCeti.oddSquarefree_iff.mpr (fun t ht => h t (ZMod.natCast_eq_one_iff_odd.mp ht)))
      have hz (i : J) : bulkProdOrd Y b odd B cor (b i) (odd i) (b o) d m = 0 := by
        rw [bulkProdOrd_eq_sum_bulkCorrelatorCoefficient Y φ deg hφ hunit B cor hIn i o d m]
        simp only [if_neg hn, zero_smul, Finset.sum_const_zero]
      change ¬ TauCeti.OddSquarefree (fun t => (deg t : ZMod 2)) m at hm
      simp only [coeffs, if_neg hm, M, hz, smul_zero, Finset.sum_const_zero, map_zero,
        Finsupp.mapDomain_zero]
  · intro hm f
    let sign (a b : J →₀ ℕ) := bulkKoszulSign (fun t => if decide (Odd (deg t)) then 1 else 0)
      ((a.toMultiset.sort ++ b.toMultiset.sort).get)
    refine novikovMatrix_convolution sign C (fun i => castR (f i)) K (coeffs f) M
      (coeffs (act f) d m) d m ?_ ?_ ?_ ?_
    · intro l k
      rw [eval _ _ _ hm]
      exact congrArg (C k d m) ((quantumDModule_divisor_expansion Y A hA L φ deg hφ hunit ξ).2 f l)
    · intro i l k
      exact actualZBulkSignedNovikovCoefficient_mul Y A hA L φ deg hφ hunit
        (castR (f i)) (K i l) k d m hm
    · intro v hv i k u
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
      exact (eval f u v.1 (hm.mono (by rw [← h]; exact le_self_add)) i k).symm
    · intro v hv i l k u
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
      exact col i l k u v.2 (hm.mono (by rw [← h]; exact le_add_self))

end HodgeAtoms
