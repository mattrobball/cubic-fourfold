module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_maps.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.native
import Mathlib.Basic.ExistsUnique

public section

open CategoryTheory
open scoped Classical TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- A bulk assignment reindexes the sorted exterior monomials in the signed
substitution formula, with the sign of the permutation reordering the odd
factors. -/
theorem novikovBulkSubstitutionProperty_ordered
    {M C : Type} [AddCommMonoid M] [AddCommMonoid C]
    (g : M →+ ℤ) (energy : M →+ ℝ)
    (henergy : ∀ β, 0 ≤ energy β)
    (henergyFin : ∀ B : ℝ, {β | energy β < B}.Finite)
    (L : ℕ) (e : Fin L → ℕ)
    (R : Subalgebra ℂ (TauCeti.NovikovSeries ℂ M energy))
    (hR : R = ESeries.finiteDegreeSubalgebra (R := ℂ) g energy)
    (pieces : ℤ → Submodule ℂ R)
    (hpieces : pieces = fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap)
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin L → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (κ : M →+ C) (hdeg : ∀ m, degC (κ m) = g m)
    (hfinite : ∀ B : ℝ, {m | wt (κ m) ≤ B}.Finite)
    (target : ConeBulkCompletionData ℂ (Polynomial ℂ)
      (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)) C degC wt d)
    (T : AlgCat ℂ) :
    ∀ (hT : target.algebra = T),
    ∀ (grading : GradedAlgebra pieces) (even : ∀ w : ℤ, Odd w → pieces w = ⊥)
      (parity : ∀ i : Fin L, ((2 - (e i : ℤ) : ℤ) : ZMod 2) = (e i : ZMod 2)),
    let τDegree : Fin L → ℤ := fun i => 2 - (e i : ℤ)
    let τParity : Fin L → ZMod 2 := fun i => (e i : ZMod 2)
    letI := grading
    let source := (zBulkSeriesRing (R := R) pieces τDegree τParity even parity).1.1
    ∀ (input : RingCat) (hsource : input = source),
    ∃! F : input →+* T,
      let asSigned (x : input) : source :=
        Eq.rec (motive := fun (S : RingCat) _ => (S : Type)) x hsource
      let q := target.quotientData
      let Eτ := {i : Fin L // Even (e i)}
      let Oτ := {i : Fin L // Odd (e i)}
      let Eb := {a : {n : ℕ // 0 < n} // Even (d a)}
      let Ob := {a : {n : ℕ // 0 < n} // Odd (d a)}
      let je : Eτ ↪ Eb :=
        ⟨fun i => ⟨j i.1, hdegree i.1 ▸ i.2⟩, fun _ _ h =>
          Subtype.ext (hj (congrArg Subtype.val h))⟩
      let jo : Oτ ↪ Ob :=
        ⟨fun i => ⟨j i.1, hdegree i.1 ▸ i.2⟩, fun _ _ h =>
          Subtype.ext (hj (congrArg Subtype.val h))⟩
      let Index := (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)
      let coeff (m : Index) (x : input) : ℂ :=
        let w := 2 * (m.1.1 : ℤ) + g m.1.2 +
          (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
        if h : ∀ i : WithBot (Fin L), Option.elim i 0 τParity = 1 →
            zBulkSignedExponent e m i ≤ 1 then
          (zBulkSeriesCoefficient (R := R) pieces τDegree τParity even parity
            w (zBulkSignedExponent e m) h (asSigned x)).1.coeff m.1.2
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
      let terms (x : input) (m : Index) := coeff m x • monomial m
      let asCompletion (x : T) : degreewiseBulkCoordinateCompletion q :=
        (hT.symm.trans target.algebra_eq) ▸ x
      EventualDegreewiseProjection q asCompletion terms F := by
  intro hT grading even parity τDegree τParity source input hsource
  subst input
  let orderedFormula : Prop :=
      let q := target.quotientData
      let Eτ := {i : Fin L // Even (e i)}
      let Oτ := {i : Fin L // Odd (e i)}
      let Eb := {a : {n : ℕ // 0 < n} // Even (d a)}
      let Ob := {a : {n : ℕ // 0 < n} // Odd (d a)}
      let je : Eτ ↪ Eb :=
        ⟨fun i => ⟨j i.1, hdegree i.1 ▸ i.2⟩, fun _ _ h =>
          Subtype.ext (hj (congrArg Subtype.val h))⟩
      let jo : Oτ ↪ Ob :=
        ⟨fun i => ⟨j i.1, hdegree i.1 ▸ i.2⟩, fun _ _ h =>
          Subtype.ext (hj (congrArg Subtype.val h))⟩
      let Index := (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)
      let coeff (m : Index) (x : source) : ℂ :=
        let w := 2 * (m.1.1 : ℤ) + g m.1.2 +
          (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
        if h : ∀ i : WithBot (Fin L), Option.elim i 0 τParity = 1 →
            zBulkSignedExponent e m i ≤ 1 then
          (zBulkSeriesCoefficient (R := R) pieces τDegree τParity even parity
            w (zBulkSignedExponent e m) h x).1.coeff m.1.2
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
      let terms (x : source) (m : Index) := coeff m x • monomial m
      let asCompletion (x : T) : degreewiseBulkCoordinateCompletion q :=
        (hT.symm.trans target.algebra_eq) ▸ x
      ∃! F : source →+* T,
        EventualDegreewiseProjection q asCompletion terms F
  have h : orderedFormula := by
    unfold orderedFormula
    intro q Eτ Oτ Eb Ob je jo Index coeff
      basis σ monomial terms asCompletion
    have hsigned := novikovBulkSubstitution_native_unique g energy henergy henergyFin
      L e R hR pieces hpieces grading even parity d j hj hdegree degC wt κ hdeg hfinite
      target T
    rw [novikovBulkSubstitutionProperty_def] at hsigned
    let nativeCoeff (m : Index) (x : source) : ℂ :=
      let w := 2 * (m.1.1 : ℤ) + g m.1.2 +
        (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
      if h : ∀ i : WithBot (Fin L), Option.elim i 0 τParity = 1 →
          zBulkSignedExponent e m i ≤ 1 then
        zBulkSignedNovikovCoefficient R pieces e even parity w m h x
      else 0
    have hCoeff (m : Index) (x : source) : nativeCoeff m x = coeff m x := by
      have admissible := zBulkSignedExponent_admissible e m
      dsimp only [nativeCoeff, coeff, τDegree, τParity]
      simp only [dite_eq_left admissible, zBulkSignedNovikovCoefficient_apply]
    let bulkBasis := (MvPolynomial.basisMonomials Eτ ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := Oτ)).ExteriorAlgebra
    let bulkMap :=
      FiniteCoordinateMapPrerequisite.finiteCoordinateInjectionData e d j hj hdegree
    let targetBulkBasis := (MvPolynomial.basisMonomials Eb ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := Ob)).ExteriorAlgebra
    let curveBasis := (Polynomial.basisMonomials ℂ).tensorProduct (AddMonoidAlgebra.basis C ℂ)
    let signedMonomial (m : Index) :=
      curveBasis (m.1.1, κ m.1.2) ⊗ₜ[ℂ] bulkMap (bulkBasis m.2)
    have hmonomial (m : Index) : signedMonomial m = monomial m := by
      have hsort := FiniteCoordinateMapPrerequisite.finiteCoordinateInjectionData_basis
        e d j hj hdegree m.2
      have hbulk := hsort.1
      exact (congrArg (fun b => curveBasis (m.1.1, κ m.1.2) ⊗ₜ[ℂ] b) hbulk).trans
        ((TensorProduct.smul_tmul ((σ m).sign) (curveBasis (m.1.1, κ m.1.2))
          (targetBulkBasis (m.2.1.embDomain je, m.2.2.map jo))).symm.trans
          ((TensorProduct.smul_tmul' ((σ m).sign) (curveBasis (m.1.1, κ m.1.2))
            (targetBulkBasis (m.2.1.embDomain je, m.2.2.map jo))).symm.trans
            (congrArg ((σ m).sign • ·)
              (Module.Basis.tensorProduct_apply' curveBasis targetBulkBasis
                ((m.1.1, κ m.1.2), (m.2.1.embDomain je, m.2.2.map jo))).symm)))
    have hs := hsigned hT
    change ∃! F : source →+* T,
      EventualDegreewiseProjection q asCompletion (fun x m => nativeCoeff m x • signedMonomial m) F at hs
    have hterms : (fun (x : source) (m : Index) => nativeCoeff m x • signedMonomial m) = terms := by
      funext x m
      rw [hmonomial, hCoeff]
    rw [hterms] at hs
    with_reducible exact hs
  with_reducible exact h

end HodgeAtoms
