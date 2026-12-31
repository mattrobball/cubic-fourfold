module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_coeffs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.api
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

attribute [local irreducible] novikovRing zBulkSeriesRing zBulkSeriesOperations quantumProduct quantumDModule actualZBulkSeriesRing

/-- In finite coefficient vectors the character part of the Novikov connection
shifts the loop exponent by one. -/
theorem qdmCoefficients_nablaQ
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (DirectSum ℕ (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (ξ : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (f : Fin (L + 1) → (quantumDModule Y A hA L φ deg hφ hunit).1)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (m : Fin (L + 1) →₀ ℕ)
    (hst : TauCeti.OddSquarefree (fun i => (deg i : ZMod 2)) m) :
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    let Q := quantumDModule Y A hA L φ deg hφ hunit
    let S := Q.1
    have hT : S = actualZBulkSeriesRing Y A hA L φ deg hφ hunit :=
      (actualZBulkSeriesRing_eq_quantumDModule_fst Y A hA L φ deg hφ hunit).symm
    let J := Fin (L + 1)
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
    let c := Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2 ξ d.1
    let b := Q.2.1 (quantumDModuleDegreeTwoLift Y A hA L φ deg hφ hunit ξ) f
    coeffs (Q.2.2.2.2.2.2.1 ξ f) d m =
      (coeffs f d m).sum (fun t a => Finsupp.single (t.1, t.2 + 1) (c * a)) +
        coeffs b d m := by
  intro Q S hT J g dτ coeffs c b
  let n := Q.2.2.2.2.2.2.1 ξ f
  let p := coeffs f d m
  let r (k : ℕ) := 2 * (k : ℤ) + g d + Finsupp.weight dτ m
  let e := Finsupp.ofSupportFinite (fun i : {i : J // Even (deg i)} => m i.1)
    (Set.finite_univ.subset (Set.subset_univ _))
  let o := Finset.univ.filter (fun i : {i : J // Odd (deg i)} => m i.1 ≠ 0)
  let read (a : J → S) (j : J) (k : ℕ) :=
    actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit (r k)
      ((k, d), (e, o)) (hT ▸ a j)
  have eval (a : J → S) (j : J) (k : ℕ) : coeffs a d m (j, k) = read a j k :=
    qdmCoefficients_apply Y A hA L φ deg hφ hunit S hT a d m j k hst
  ext ⟨j, k⟩
  rw [Finsupp.add_apply, eval n, eval b, Finsupp.sum_apply]
  have conn (l : ℕ) := quantumDModule_nablaQ_signed Y A hA L φ deg hφ hunit
    (r l) ((l, d), (e, o)) ξ f j
  cases k with
  | zero =>
    simp only [Finsupp.sum, Finsupp.single_apply, Prod.mk.injEq, Nat.succ_ne_zero,
      and_false, if_false, Finset.sum_const_zero, zero_add]
    exact (conn 0).2
  | succ l =>
    have shift : p.sum (fun t a => Finsupp.single (t.1, t.2 + 1) (c * a) (j, l + 1)) =
        c * p (j, l) := by
      unfold Finsupp.sum
      rw [Finset.sum_eq_single (j, l)]
      · exact Finsupp.single_eq_same
      · rintro ⟨i, k⟩ _ h
        simp only [Finsupp.single_apply, Prod.mk.injEq, Nat.succ.injEq]
        exact if_neg (fun e => h (Prod.ext e.1 e.2))
      · intro h
        simp [Finsupp.notMem_support_iff.mp h]
    rw [shift, show p (j, l) = read f j l from eval f j l]
    have hr : r (l + 1) = r l + 2 := by unfold r; omega
    unfold read
    rw [hr]
    exact (conn l).1

end HodgeAtoms
