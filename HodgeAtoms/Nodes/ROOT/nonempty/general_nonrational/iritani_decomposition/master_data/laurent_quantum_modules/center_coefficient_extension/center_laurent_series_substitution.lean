module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_series_substitution_public.centerLaurentSeriesSubstitutionSpec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_source_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_exponent_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.additive_weight_finite_sublevel_nonneg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations_public.EventualDegreewiseProjection

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped BigOperators Classical TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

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
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ)
    (wt : C →+ ℝ) (degA : ℤ)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (tgt : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)

local notation "MZ" => effectiveNumericalCurveClasses Z.over.hom
local notation "Bcenter" => actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit

set_option cleanup.letToHave false in

/-- Extend the reindexing of signed Novikov, Laurent and bulk monomials to the two
degreewise completions. Finiteness of the inverse images of bounded target energy controls
the coefficient sums, including when distinct center curves have the same image. -/
@[blueprint "center_laurent_series_substitution"]
theorem centerLaurentSeriesSubstitution
    (π : MZ →+ C) (ν : MZ →+ ℤ)
    (hfinite : ∀ B : ℝ, {c | wt (π c) < B}.Finite)
    (hdeg : ∀ c, degC (π c) + ν c * degA =
      novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) c)
    (T : AlgCat ℂ) (hT : tgt.algebra = T) :
    ∃ F : Bcenter →+* T,
      centerLaurentSeriesSubstitutionSpec Z AZ hAZ L φ e hφ hunit d j hj hd
        C degC wt degA laur tgt π ν T F := by
  classical
  let n := TopologicalSpace.dim Z.over.left
  let g := novikov_ring.actualNovikovGrading Z.over n
  let Rr := novikovRing ℂ Z.over n AZ hAZ
  let pieces : ℤ → Submodule ℂ Rr := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Z.over.hom AZ)
      g w).comap Rr.val.toLinearMap
  let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
  let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
  have series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (τDegree i : ZMod 2) = τParity i) := by
    obtain ⟨grading, even, parity, _⟩ :=
      finiteSuperPowerSeries Z AZ hAZ L φ e hφ hunit
    exact ⟨grading, even, parity⟩
  letI : GradedAlgebra pieces := series.choose
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let W : MZ →+ ℝ := wt.comp π
  have hW := additiveWeightFiniteSublevelNonneg W hfinite
  let zGrading : ℤ → Submodule ℂ (Polynomial ℂ) :=
    AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)
  have hGPoly : ∀ w (p : Polynomial ℂ), p ∈ zGrading w ↔
      ∀ j : ℕ, p.coeff j ≠ 0 → (j : ℤ) * 2 = w := by
    intro w p
    constructor
    · intro hp j hj
      have h := (AddMonoidAlgebra.mem_gradeBy_iff (R := ℂ)
        (f := multiplesHom ℤ 2) w p).mp hp (Finsupp.mem_support_iff.mpr hj)
      simpa [multiplesHom_apply, nsmul_eq_mul, mul_comm] using h
    · intro hp
      refine (AddMonoidAlgebra.mem_gradeBy_iff (R := ℂ)
        (f := multiplesHom ℤ 2) w p).mpr ?_
      intro j hj
      have h := hp j (Finsupp.mem_support_iff.mp hj)
      show (multiplesHom ℤ 2) j = w
      simpa [multiplesHom_apply, nsmul_eq_mul, mul_comm] using h
  let srcData := coneBulkGradedCompletion ℂ (Polynomial ℂ) zGrading
    (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
    (SetLike.one_mem_graded zGrading) (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
    MZ g W hW.1 d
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
  let signedCoeff := zBulkSeriesCoefficient (R := Rr) pieces τDegree τParity
    series.choose_spec.1 series.choose_spec.2
  let coeffGeo (m : Index) (x : Bcenter) : ℂ :=
    let w := 2 * (m.1.1 : ℤ) + g m.1.2 +
      (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
    if h : ∀ i : WithBot (Fin (L + 1)), Option.elim i 0 τParity = 1 →
        exponent m i ≤ 1 then
      (signedCoeff w (exponent m) h x).1.coeff m.1.2
    else 0
  let coeffSpec (m : Index) (x : Bcenter) : ℂ :=
    if h : ∀ i : WithBot (Fin (L + 1)), Option.elim i 0 τParity = 1 →
        exponent m i ≤ 1 then
      (signedCoeff (g m.1.2 + Finsupp.weight
          (fun i : WithBot (Fin (L + 1)) => Option.elim i 2 τDegree)
          (exponent m)) (exponent m) h x).1.coeff m.1.2
    else 0
  let bulkBasis := (MvPolynomial.basisMonomials Eb ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := Ob)).ExteriorAlgebra
  let σ (m : Index) : Equiv.Perm (Fin m.2.2.card) :=
    (m.2.2.orderIsoOfFin rfl).toEquiv.trans
      ((m.2.2.equivMap jo).trans
        ((m.2.2.map jo).orderIsoOfFin (Finset.card_map (f := jo))).toEquiv.symm)
  let basis1 := ((Polynomial.basisMonomials ℂ).tensorProduct
      (AddMonoidAlgebra.basis MZ ℂ)).tensorProduct bulkBasis
  let monomial1 (m : Index) := (σ m).sign •
    basis1 ((m.1.1, m.1.2), (m.2.1.embDomain je, m.2.2.map jo))
  have hexp1 := centerLaurentSourceExpansion
    Z AZ hAZ L φ e hφ hunit d j hj hd W hW.2 srcData series
  let F1 : Bcenter →+* degreewiseBulkCoordinateCompletion srcData.quotData :=
    hexp1.choose
  have hF1 : EventualDegreewiseProjection srcData.quotData id
      (fun x m => coeffGeo m x • monomial1 m) F1 :=
    hexp1.choose_spec.1
  have hcoeff0 : ∀ (x : Bcenter) (w : ℤ),
      x ∈ (zBulkSeriesRing (R := Rr) pieces τDegree τParity
          series.choose_spec.1 series.choose_spec.2).1.2.2 w →
      ∀ m : Index, ((m.1.1 : ℤ) * 2 + g m.1.2 +
          (CountableSuperPolynomialAlgebra.monomialBidegree d
            (m.2.1.embDomain je, m.2.2.map jo)).1 ≠ w) →
        coeffGeo m x = 0 :=
    hexp1.choose_spec.2
  have hexp2 := centerLaurentTransport
    ℂ 2 degA laur.1 laur.2.2.2.1 laur.2.2.2.2 d
    zGrading hGPoly MZ g W C degC wt srcData tgt π ν hdeg (fun c => rfl)
    (fun m => m.1.1) (fun m => m.1.2)
    (fun m => (m.2.1.embDomain je, m.2.2.map jo))
    (fun m => (σ m).sign) (fun x m => coeffGeo m x) F1 hF1 T hT
  let F : Bcenter →+* T := hexp2.choose
  have hFev : EventualDegreewiseProjection tgt.quotData
      (fun y => (hT.symm.trans tgt.algebra_eq) ▸ y)
      (fun x m => coeffGeo m x • ((σ m).sign •
        ((laur.2.2.2.2.polynomialMap
            (LaurentPolynomial.C (Polynomial.X ^ m.1.1) *
              LaurentPolynomial.T (ν m.1.2))) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single (π m.1.2) (1 : ℂ)) ⊗ₜ[ℂ]
        bulkBasis (m.2.1.embDomain je, m.2.2.map jo))) F :=
    hexp2.choose_spec.1
  have hoff : ∀ (x : Bcenter) (w : ℤ),
      (∀ m : Index, ((m.1.1 : ℤ) * 2 + g m.1.2 +
          (CountableSuperPolynomialAlgebra.monomialBidegree d
            (m.2.1.embDomain je, m.2.2.map jo)).1 ≠ w) →
        coeffGeo m x = 0) →
      ∀ v : ℤ, v ≠ w →
        degreewiseCompletionComponent tgt.quotData
          ((hT.symm.trans tgt.algebra_eq) ▸ F x) v = 0 :=
    hexp2.choose_spec.2
  refine ⟨F, hT, ?_, ?_⟩
  · intro w x hx v hv
    exact hoff x w (fun m hm => hcoeff0 x w hx m hm) v hv
  · intro x w N
    have hcoeffEq : ∀ (m : Index) (x : Bcenter), coeffGeo m x = coeffSpec m x := by
      intro m x
      have hdegEq : g m.1.2 + Finsupp.weight
            (fun i : WithBot (Fin (L + 1)) => Option.elim i 2 τDegree)
            (exponent m)
          = 2 * (m.1.1 : ℤ) + g m.1.2 +
            (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1 := by
        have h1 : Finsupp.weight
              (fun i : WithBot (Fin (L + 1)) => Option.elim i 2 τDegree)
              (exponent m)
            = 2 * (m.1.1 : ℤ) +
              (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1 := by
          have h := (@centerLaurentExponentWeight.{0, 0} _ _ e m).1
          rw [zBulkSignedExponent_def] at h
          exact h
        rw [h1]
        ring
      by_cases h : ∀ i : WithBot (Fin (L + 1)), Option.elim i 0 τParity = 1 →
          exponent m i ≤ 1
      · have e1 : coeffGeo m x = (signedCoeff (2 * (m.1.1 : ℤ) + g m.1.2 +
              (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1)
              (exponent m) h x).1.coeff m.1.2 := dif_pos h
        have e2 : coeffSpec m x = (signedCoeff (g m.1.2 + Finsupp.weight
              (fun i : WithBot (Fin (L + 1)) => Option.elim i 2 τDegree)
              (exponent m)) (exponent m) h x).1.coeff m.1.2 := dif_pos h
        rw [e1, e2, hdegEq]
      · have e1 : coeffGeo m x = 0 := dif_neg h
        have e2 : coeffSpec m x = 0 := dif_neg h
        rw [e1, e2]
    have htermsEq : (fun x m => coeffGeo m x • ((σ m).sign •
          ((laur.2.2.2.2.polynomialMap
              (LaurentPolynomial.C (Polynomial.X ^ m.1.1) *
                LaurentPolynomial.T (ν m.1.2))) ⊗ₜ[ℂ]
            AddMonoidAlgebra.single (π m.1.2) (1 : ℂ)) ⊗ₜ[ℂ]
          bulkBasis (m.2.1.embDomain je, m.2.2.map jo))) =
        (fun x m => coeffSpec m x • ((σ m).sign •
          ((laur.2.2.2.2.polynomialMap
              (LaurentPolynomial.C (Polynomial.X ^ m.1.1) *
                LaurentPolynomial.T (ν m.1.2))) ⊗ₜ[ℂ]
            AddMonoidAlgebra.single (π m.1.2) (1 : ℂ)) ⊗ₜ[ℂ]
          bulkBasis (m.2.1.embDomain je, m.2.2.map jo))) := by
      funext x m
      rw [hcoeffEq m x]
    have hFev2 : EventualDegreewiseProjection tgt.quotData
        (fun y => (hT.symm.trans tgt.algebra_eq) ▸ y)
        (fun x m => coeffSpec m x • ((σ m).sign •
          ((laur.2.2.2.2.polynomialMap
              (LaurentPolynomial.C (Polynomial.X ^ m.1.1) *
                LaurentPolynomial.T (ν m.1.2))) ⊗ₜ[ℂ]
            AddMonoidAlgebra.single (π m.1.2) (1 : ℂ)) ⊗ₜ[ℂ]
          bulkBasis (m.2.1.embDomain je, m.2.2.map jo))) F :=
      htermsEq ▸ hFev
    exact (eventualDegreewiseProjection_iff tgt.quotData _ _ F).mp hFev2 x w N

end

end HodgeAtoms
