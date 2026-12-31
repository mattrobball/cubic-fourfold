module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution_public.geometric_ordered_quotient

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped BigOperators Classical TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open BlowupCoefficientRings


set_option cleanup.letToHave false in
/-- Reindex the actual signed bulk series along an injective, degree-preserving curve
map with finite inverse images of weight sublevels. At every degree and quotient level,
the map is evaluated by the eventually constant finite sums of the reindexed monomials,
each multiplied by the sign of the permutation reordering its odd bulk factors. -/
@[blueprint "novikov_bulk_substitution"]
theorem novikovBulkSubstitution_exists
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt : ∀ c, 0 ≤ wt c)
    (κ : effectiveNumericalCurveClasses Y.over.hom →+ C) (hκ : Function.Injective κ)
    (hfinite : ∀ B : ℝ, {m | wt (κ m) ≤ B}.Finite)
    (hdeg : ∀ m, degC (κ m) = novikov_ring.actualNovikovGrading Y.over
      (TopologicalSpace.dim Y.over.left) m)
    (T : AlgCat ℂ) :
    let n := TopologicalSpace.dim Y.over.left
    let g := novikov_ring.actualNovikovGrading Y.over n
    let R := novikovRing ℂ Y.over n A hA
    let pieces : ℤ → Submodule ℂ R := fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
        g w).comap R.val.toLinearMap
    let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
    let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
    have series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
        (∀ i, (τDegree i : ZMod 2) = τParity i) := by
      obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Y A hA L φ e hφ hunit
      exact ⟨grading, even, parity⟩
    letI : GradedAlgebra pieces := series.choose
    let even := series.choose_spec.1
    let parity := series.choose_spec.2
    let source := actualZBulkSeriesRing Y A hA L φ e hφ hunit
    let signedCoeff := zBulkSeriesCoefficient (R := R) pieces τDegree τParity even parity
    let zGrading : ℤ → Submodule ℂ (Polynomial ℂ) :=
      AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)
    let target := coneBulkGradedCompletion ℂ (Polynomial ℂ) zGrading
      (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
      (SetLike.one_mem_graded zGrading) (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
      C degC wt hwt d
    let q := target.quotData
    let Eτ := {i : Fin (L + 1) // Even (e i)}
    let Oτ := {i : Fin (L + 1) // Odd (e i)}
    let Eb := {a : {n : ℕ // 0 < n} // Even (d a)}
    let Ob := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let je : Eτ ↪ Eb :=
      ⟨fun i => ⟨j i.1, hdegree i.1 ▸ i.2⟩, fun _ _ h =>
        Subtype.ext (hj (congrArg Subtype.val h))⟩
    let jo : Oτ ↪ Ob :=
      ⟨fun i => ⟨j i.1, hdegree i.1 ▸ i.2⟩, fun _ _ h =>
        Subtype.ext (hj (congrArg Subtype.val h))⟩
    let addZ : Eτ ↪ WithBot (Fin (L + 1)) :=
      ⟨fun i => i.1, fun _ _ h => Subtype.ext (WithBot.coe_injective h)⟩
    let Index := (ℕ × effectiveNumericalCurveClasses Y.over.hom) × ((Eτ →₀ ℕ) × Finset Oτ)
    let exponent (m : Index) : WithBot (Fin (L + 1)) →₀ ℕ :=
      Finsupp.single ⊥ m.1.1 + m.2.1.embDomain addZ +
        ∑ i ∈ m.2.2, Finsupp.single (↑i.1 : WithBot (Fin (L + 1))) 1
    let coeff (m : Index) (x : source) : ℂ :=
      let w := 2 * (m.1.1 : ℤ) + g m.1.2 +
        (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
      if h : ∀ i : WithBot (Fin (L + 1)), Option.elim i 0 τParity = 1 →
          exponent m i ≤ 1 then
        let a : R := signedCoeff w (exponent m) h x
        a.1.coeff m.1.2
      else 0
    let basis := ((Polynomial.basisMonomials ℂ).tensorProduct
        (AddMonoidAlgebra.basis C ℂ)).tensorProduct
      ((MvPolynomial.basisMonomials Eb ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := Ob)).ExteriorAlgebra)
    let σ (m : Index) : Equiv.Perm (Fin m.2.2.card) :=
      (m.2.2.orderIsoOfFin rfl).toEquiv.trans
        ((m.2.2.equivMap jo).trans
          ((m.2.2.map jo).orderIsoOfFin (Finset.card_map (f := jo))).toEquiv.symm)
    let monomial (m : Index) := (σ m).sign •
      basis ((m.1.1, κ m.1.2), (m.2.1.embDomain je, m.2.2.map jo))
    let project (w : ℤ) (N : ℕ) (x : degreewiseBulkCoordinateCompletion q) :=
      (q.quotientTower w).limπ N (degreewiseCompletionComponent q x w)
    ∀ (hT : target.algebra = T),
      let asCompletion (x : T) : degreewiseBulkCoordinateCompletion q :=
        (hT.symm.trans target.algebra_eq) ▸ x
      ∃! F : source →+* T,
        ∀ (x : source) (w : ℤ) (N : ℕ), ∃ s : Finset Index,
          ∀ t : Finset Index, s ⊆ t →
            project w N (asCompletion (F x)) = project w N
              (degreewiseCompletionCanonicalMap q (∑ m ∈ t, coeff m x • monomial m)) := by
  with_reducible
    intro n g R pieces τDegree τParity series even parity source signedCoeff
      zGrading target q Eτ Oτ Eb Ob je jo addZ Index exponent coeff basis σ monomial project
      hT asCompletion
  clear_value target
  clear_value series
  with_reducible
    have solve := novikovBulkSubstitution_geometricOrdered Y A hA L φ e hφ hunit
      d j hj hdegree C degC wt κ hfinite hdeg target T
    have solution := solve series hT
  convert solution using 2

end HodgeAtoms
