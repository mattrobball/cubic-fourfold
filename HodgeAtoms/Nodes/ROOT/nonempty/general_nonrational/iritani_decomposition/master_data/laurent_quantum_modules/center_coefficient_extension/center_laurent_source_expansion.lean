module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations_public.EventualDegreewiseProjection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.native.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations_public.eventual_projection_from_presented_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_exponent_weight
import Mathlib.Basic.ExistsUnique

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped BigOperators Classical TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open BlowupCoefficientRings

set_option quotPrecheck false

section

variable (Z : SmoothProjectiveComplexVariety)
    (AZ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme)
    (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hd : ∀ i, d (j i) = e i)

local notation "MZ" => effectiveNumericalCurveClasses Z.over.hom

set_option cleanup.letToHave false in
/-- The signed substitution into a polynomial cone presentation over the
source curve monoid at the identity curve map, characterized by the
eventual degreewise projection into the presented target algebra. -/
theorem centerLaurentSourceOrdered
    (W : MZ →+ ℝ) (hWfin : ∀ B : ℝ, {m | W m ≤ B}.Finite)
    (src : ConeBulkCompletionData ℂ (Polynomial ℂ)
      (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)) MZ
      (novikov_ring.actualNovikovGrading Z.over
        (TopologicalSpace.dim Z.over.left)) W d)
    (T : AlgCat ℂ) :
    let n := TopologicalSpace.dim Z.over.left
    let g := novikov_ring.actualNovikovGrading Z.over n
    let R := novikovRing ℂ Z.over n AZ hAZ
    let pieces : ℤ → Submodule ℂ R := fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Z.over.hom AZ)
        g w).comap R.val.toLinearMap
    let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
    let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
    ∀ (series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
        (∀ i, (τDegree i : ZMod 2) = τParity i)),
    letI : GradedAlgebra pieces := series.choose
    let even := series.choose_spec.1
    let parity := series.choose_spec.2
    let source := actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit
    let signedCoeff := zBulkSeriesCoefficient (R := R) pieces τDegree τParity even parity
    let q := src.quotData
    let Eτ := {i : Fin (L + 1) // Even (e i)}
    let Oτ := {i : Fin (L + 1) // Odd (e i)}
    let Eb := {a : {n : ℕ // 0 < n} // Even (d a)}
    let Ob := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let je : Eτ ↪ Eb :=
      ⟨fun i => ⟨j i.1, hd i.1 ▸ i.2⟩, fun _ _ h =>
        Subtype.ext (hj (congrArg Subtype.val h))⟩
    let jo : Oτ ↪ Ob :=
      ⟨fun i => ⟨j i.1, hd i.1 ▸ i.2⟩, fun _ _ h =>
        Subtype.ext (hj (congrArg Subtype.val h))⟩
    let addZ : Eτ ↪ WithBot (Fin (L + 1)) :=
      ⟨fun i => i.1, fun _ _ h => Subtype.ext (WithBot.coe_injective h)⟩
    let Index := (ℕ × MZ) × ((Eτ →₀ ℕ) × Finset Oτ)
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
        (AddMonoidAlgebra.basis MZ ℂ)).tensorProduct
      ((MvPolynomial.basisMonomials Eb ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := Ob)).ExteriorAlgebra)
    let σ (m : Index) : Equiv.Perm (Fin m.2.2.card) :=
      (m.2.2.orderIsoOfFin rfl).toEquiv.trans
        ((m.2.2.equivMap jo).trans
          ((m.2.2.map jo).orderIsoOfFin (Finset.card_map (f := jo))).toEquiv.symm)
    let monomial (m : Index) := (σ m).sign •
      basis ((m.1.1, m.1.2), (m.2.1.embDomain je, m.2.2.map jo))
    ∀ (hT : src.algebra = T),
      let asCompletion (x : T) : degreewiseBulkCoordinateCompletion q :=
        (hT.symm.trans src.algebra_eq) ▸ x
      ∃! F : source →+* T,
        EventualDegreewiseProjection q asCompletion
          (fun x m => coeff m x • monomial m) F := by
  have hSource := actualZBulkSeriesRing.eq_def Z AZ hAZ L φ e hφ hunit
  with_reducible
    intro n g R pieces τDegree τParity series even parity source signedCoeff
      q Eτ Oτ Eb Ob je jo addZ Index exponent coeff basis σ monomial
      hT asCompletion
  let monoidM : AddCommMonoid MZ :=
    AddSubmonoidClass.toAddCommMonoid (effectiveNumericalCurveClasses Z.over.hom)
  let energy := energyOnEffectiveNumericalClasses Z.over.hom AZ
  obtain ⟨henergy, henergyFin⟩ := ampleEnergy_nonneg_and_finite Z.over.hom AZ hAZ
  have hR := novikovRing_eq_finiteDegreeSubalgebra ℂ Z.over n AZ hAZ
  let canonical := (fun {S S' : RingCat} (_ : S = S') => S') hSource
  let asSigned (x : source) : canonical :=
    Eq.rec (motive := fun (S : RingCat) _ => (S : Type)) x hSource
  let degree (m : Index) := 2 * (m.1.1 : ℤ) + g m.1.2 +
    (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
  with_reducible_and_instances
    let readAt (m : Index) (a : WithBot (Fin (L + 1)) →₀ ℕ) (x : canonical) : ℂ :=
      if h : ∀ i : WithBot (Fin (L + 1)), Option.elim i 0 τParity = 1 → a i ≤ 1 then
        (signedCoeff (degree m) a h x).1.coeff m.1.2
      else 0
  let orderedCoeff (m : Index) (x : canonical) : ℂ :=
    readAt m (zBulkSignedExponent e m) x
  have hCoeff (m : Index) (x : source) : orderedCoeff m (asSigned x) = coeff m x := by
    have hExponent : zBulkSignedExponent e m = exponent m := zBulkSignedExponent_def e m
    let xSigned : canonical := x
    have hElement : asSigned x = xSigned :=
      eq_of_heq (eqRec_heq (φ := fun (S : RingCat) => (S : Type)) hSource x)
    have hRead := congrArg (fun a => readAt m a xSigned) hExponent
    with_reducible_and_instances exact (congrArg (orderedCoeff m) hElement).trans hRead
  have hTerms :
      (fun (x : source) (m : Index) => orderedCoeff m (asSigned x) • monomial m) =
      (fun (x : source) (m : Index) => coeff m x • monomial m) := by
    funext x m
    exact congrArg (fun c : ℂ => c • monomial m) (hCoeff m x)
  have hfinite' : ∀ B : ℝ, {m | W ((AddMonoidHom.id MZ) m) ≤ B}.Finite :=
    fun B => by
      simp only [AddMonoidHom.id_apply]
      exact hWfin B
  with_reducible
    have ordered := @novikovBulkSubstitutionProperty_ordered
      MZ MZ monoidM (inferInstance : AddCommMonoid MZ) g energy henergy henergyFin
      (L + 1) e R hR pieces rfl d j hj hd g W (AddMonoidHom.id MZ) (fun m => rfl)
      hfinite' src T hT series.choose even parity source hSource
  change ∃! F : source →+* T,
    EventualDegreewiseProjection q asCompletion
      (fun x m => orderedCoeff m (asSigned x) • monomial m) F at ordered
  rw [hTerms] at ordered
  exact ordered

set_option cleanup.letToHave false in
/-- The signed series coefficient at an index vanishes for a homogeneous
input unless the reindexed polynomial grade of the index equals the input
grade. -/
theorem centerLaurentCoeffOffGrade :
    let n := TopologicalSpace.dim Z.over.left
    let g := novikov_ring.actualNovikovGrading Z.over n
    let R := novikovRing ℂ Z.over n AZ hAZ
    let pieces : ℤ → Submodule ℂ R := fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Z.over.hom AZ)
        g w).comap R.val.toLinearMap
    let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
    let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
    ∀ (series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
        (∀ i, (τDegree i : ZMod 2) = τParity i)),
    letI : GradedAlgebra pieces := series.choose
    let even := series.choose_spec.1
    let parity := series.choose_spec.2
    let source := actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit
    let signedCoeff := zBulkSeriesCoefficient (R := R) pieces τDegree τParity even parity
    let Eτ := {i : Fin (L + 1) // Even (e i)}
    let Oτ := {i : Fin (L + 1) // Odd (e i)}
    let Eb := {a : {n : ℕ // 0 < n} // Even (d a)}
    let Ob := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let je : Eτ ↪ Eb :=
      ⟨fun i => ⟨j i.1, hd i.1 ▸ i.2⟩, fun _ _ h =>
        Subtype.ext (hj (congrArg Subtype.val h))⟩
    let jo : Oτ ↪ Ob :=
      ⟨fun i => ⟨j i.1, hd i.1 ▸ i.2⟩, fun _ _ h =>
        Subtype.ext (hj (congrArg Subtype.val h))⟩
    let addZ : Eτ ↪ WithBot (Fin (L + 1)) :=
      ⟨fun i => i.1, fun _ _ h => Subtype.ext (WithBot.coe_injective h)⟩
    let Index := (ℕ × MZ) × ((Eτ →₀ ℕ) × Finset Oτ)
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
    ∀ (x : source) (w : ℤ),
      x ∈ (zBulkSeriesRing (R := R) pieces τDegree τParity even parity).1.2.2 w →
      ∀ m : Index, ((m.1.1 : ℤ) * 2 + g m.1.2 +
          (CountableSuperPolynomialAlgebra.monomialBidegree d
            (m.2.1.embDomain je, m.2.2.map jo)).1 ≠ w) →
        coeff m x = 0 := by
  with_reducible
    intro n g R pieces τDegree τParity series even parity source signedCoeff
      Eτ Oτ Eb Ob je jo addZ Index exponent coeff
  letI : GradedAlgebra pieces := series.choose
  intro x w hx m hm
  by_cases h : ∀ i : WithBot (Fin (L + 1)), Option.elim i 0 τParity = 1 →
      exponent m i ≤ 1
  · have hbideg : (CountableSuperPolynomialAlgebra.monomialBidegree d
        (m.2.1.embDomain je, m.2.2.map jo)).1 =
        (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1 :=
      (centerLaurentExponentWeight e m).2 d je jo (fun i => hd i.1)
        (fun i => hd i.1)
    have hvw : w ≠ 2 * (m.1.1 : ℤ) + g m.1.2 +
        (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1 := by
      intro heq
      apply hm
      rw [hbideg, heq]
      ring
    obtain ⟨a, ha⟩ := hx
    have hcoeff : coeff m x = (signedCoeff (2 * (m.1.1 : ℤ) + g m.1.2 +
          (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1)
          (exponent m) h x).1.coeff m.1.2 := dif_pos h
    have hzero : signedCoeff (2 * (m.1.1 : ℤ) + g m.1.2 +
          (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1)
          (exponent m) h x = 0 := by
      rw [← ha]
      have hZParity : ∀ j : WithBot (Fin (L + 1)),
          ((Option.elim j 2 τDegree : ℤ) : ZMod 2) =
            Option.elim j 0 τParity := by
        intro j
        cases j with
        | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
        | coe j => exact parity j
      let zDegree : WithBot (Fin (L + 1)) → ℤ := fun j => Option.elim j 2 τDegree
      let zParity : WithBot (Fin (L + 1)) → ZMod 2 :=
        fun j => Option.elim j 0 τParity
      let F := @signedCoefficientFamily ℂ R _ _ _ pieces series.choose
        (WithBot (Fin (L + 1))) _ _ zDegree zParity even hZParity
      letI : ∀ w : ℤ, AddCommGroup (F.2.2.2.1 w) := by
        intro v
        change AddCommGroup (∀ K : ↥F.2.2.1,
          ↥(pieces (v - Finsupp.weight zDegree K.1)))
        exact @Pi.addCommGroup (↥F.2.2.1)
          (fun K => ↥(pieces (v - Finsupp.weight zDegree K.1)))
          (fun K => @Submodule.addCommGroup ℂ R _
            (inferInstanceAs (AddCommGroup (novikovRing ℂ Z.over n AZ hAZ)))
            (inferInstanceAs (Module ℂ (novikovRing ℂ Z.over n AZ hAZ)))
            (pieces (v - Finsupp.weight zDegree K.1)))
      show ((DirectSum.of _ w a) (2 * (m.1.1 : ℤ) + g m.1.2 +
          (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1)
          ⟨exponent m, h⟩ : R) = 0
      rw [DirectSum.of_eq_of_ne w (2 * (m.1.1 : ℤ) + g m.1.2 +
          (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1) a
          (Ne.symm hvw)]
      rfl
    rw [hcoeff, hzero]
    simp
  · exact dif_neg h

set_option cleanup.letToHave false in
/-- The signed substitution into a polynomial cone presentation over the
source curve monoid, as an eventual degreewise projection with identity
transport. The coefficient of an index `((k, c), b)` is the signed series
coefficient in total degree `2k + g c + (bidegree of b).1`; for a
homogeneous input of grade `w` it vanishes unless the reindexed target
polynomial grade `(k : ℤ) * 2 + g c + (bidegree for d).1` equals `w`. -/
theorem centerLaurentSourceExpansion
    (W : MZ →+ ℝ) (hWfin : ∀ B : ℝ, {m | W m ≤ B}.Finite)
    (src : ConeBulkCompletionData ℂ (Polynomial ℂ)
      (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)) MZ
      (novikov_ring.actualNovikovGrading Z.over
        (TopologicalSpace.dim Z.over.left)) W d) :
    let n := TopologicalSpace.dim Z.over.left
    let g := novikov_ring.actualNovikovGrading Z.over n
    let R := novikovRing ℂ Z.over n AZ hAZ
    let pieces : ℤ → Submodule ℂ R := fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Z.over.hom AZ)
        g w).comap R.val.toLinearMap
    let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
    let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
    ∀ (series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
        (∀ i, (τDegree i : ZMod 2) = τParity i)),
    letI : GradedAlgebra pieces := series.choose
    let even := series.choose_spec.1
    let parity := series.choose_spec.2
    let source := actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit
    let signedCoeff := zBulkSeriesCoefficient (R := R) pieces τDegree τParity even parity
    let q := src.quotData
    let Eτ := {i : Fin (L + 1) // Even (e i)}
    let Oτ := {i : Fin (L + 1) // Odd (e i)}
    let Eb := {a : {n : ℕ // 0 < n} // Even (d a)}
    let Ob := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let je : Eτ ↪ Eb :=
      ⟨fun i => ⟨j i.1, hd i.1 ▸ i.2⟩, fun _ _ h =>
        Subtype.ext (hj (congrArg Subtype.val h))⟩
    let jo : Oτ ↪ Ob :=
      ⟨fun i => ⟨j i.1, hd i.1 ▸ i.2⟩, fun _ _ h =>
        Subtype.ext (hj (congrArg Subtype.val h))⟩
    let addZ : Eτ ↪ WithBot (Fin (L + 1)) :=
      ⟨fun i => i.1, fun _ _ h => Subtype.ext (WithBot.coe_injective h)⟩
    let Index := (ℕ × MZ) × ((Eτ →₀ ℕ) × Finset Oτ)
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
        (AddMonoidAlgebra.basis MZ ℂ)).tensorProduct
      ((MvPolynomial.basisMonomials Eb ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := Ob)).ExteriorAlgebra)
    let σ (m : Index) : Equiv.Perm (Fin m.2.2.card) :=
      (m.2.2.orderIsoOfFin rfl).toEquiv.trans
        ((m.2.2.equivMap jo).trans
          ((m.2.2.map jo).orderIsoOfFin (Finset.card_map (f := jo))).toEquiv.symm)
    let monomial (m : Index) := (σ m).sign •
      basis ((m.1.1, m.1.2), (m.2.1.embDomain je, m.2.2.map jo))
    ∃ F1 : source →+* degreewiseBulkCoordinateCompletion q,
      EventualDegreewiseProjection q id
          (fun x m => coeff m x • monomial m) F1 ∧
        (∀ (x : source) (w : ℤ),
          x ∈ (zBulkSeriesRing (R := R) pieces τDegree τParity even parity).1.2.2 w →
          ∀ m : Index, ((m.1.1 : ℤ) * 2 + g m.1.2 +
              (CountableSuperPolynomialAlgebra.monomialBidegree d
                (m.2.1.embDomain je, m.2.2.map jo)).1 ≠ w) →
            coeff m x = 0) := by
  with_reducible
    intro n g R pieces τDegree τParity series even parity source signedCoeff
      q Eτ Oτ Eb Ob je jo addZ Index exponent coeff basis σ monomial
  have hOrdered := centerLaurentSourceOrdered
    Z AZ hAZ L φ e hφ hunit d j hj hd W hWfin src src.algebra series rfl
  obtain ⟨FS, hFS, _huniq⟩ := hOrdered
  obtain ⟨F1, hF1⟩ := eventualProjectionFromPresentedTransport q src.algebra
    src.algebra_eq (fun x m => coeff m x • monomial m) ⟨FS, hFS⟩
  refine ⟨F1, hF1, ?_⟩
  intro x w hx m hm
  exact centerLaurentCoeffOffGrade
    Z AZ hAZ L φ e hφ hunit d j hj hd series x w hx m hm

end

end HodgeAtoms
