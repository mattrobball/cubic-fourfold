module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion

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
/-- The center substitution preserves homogeneous components and at each target quotient is
the eventual finite sum of the reindexed center monomials. Each coefficient is read in the
source degree of its curve and z/bulk monomial. Its polynomial action keeps z and carries
each bulk coordinate to the copy with index j. -/
noncomputable def centerLaurentSeriesSubstitutionSpec
    (π : MZ →+ C) (ν : MZ →+ ℤ)
    (T : AlgCat ℂ) (F : Bcenter →+* T) : Prop :=
  let n := TopologicalSpace.dim Z.over.left
  let g := novikov_ring.actualNovikovGrading Z.over n
  let R := novikovRing ℂ Z.over n AZ hAZ
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Z.over.hom AZ)
      g w).comap R.val.toLinearMap
  let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
  let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
  have series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (τDegree i : ZMod 2) = τParity i) := by
    obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Z AZ hAZ L φ e hφ hunit
    exact ⟨grading, even, parity⟩
  letI : GradedAlgebra pieces := series.choose
  let src := zBulkSeriesRing (R := R) pieces τDegree τParity
    series.choose_spec.1 series.choose_spec.2
  let signedCoeff := zBulkSeriesCoefficient (R := R) pieces τDegree τParity
    series.choose_spec.1 series.choose_spec.2
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let q := tgt.quotData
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
  let coeff (m : Index) (x : Bcenter) : ℂ :=
    if h : ∀ i : WithBot (Fin (L + 1)), Option.elim i 0 τParity = 1 →
        exponent m i ≤ 1 then
      (signedCoeff (g m.1.2 + Finsupp.weight (fun i : WithBot (Fin (L + 1)) =>
        Option.elim i 2 τDegree) (exponent m)) (exponent m) h x).1.coeff m.1.2
    else 0
  let bulkBasis := (MvPolynomial.basisMonomials Eb ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := Ob)).ExteriorAlgebra
  let σ (m : Index) : Equiv.Perm (Fin m.2.2.card) :=
    (m.2.2.orderIsoOfFin rfl).toEquiv.trans
      ((m.2.2.equivMap jo).trans
        ((m.2.2.map jo).orderIsoOfFin (Finset.card_map (f := jo))).toEquiv.symm)
  let monomial (m : Index) := (σ m).sign •
    ((laur.2.2.2.2.1.2.1
        (LaurentPolynomial.C (Polynomial.X ^ m.1.1) * LaurentPolynomial.T (ν m.1.2))
      ⊗ₜ[ℂ] AddMonoidAlgebra.single (π m.1.2) (1 : ℂ)) ⊗ₜ[ℂ]
      bulkBasis (m.2.1.embDomain je, m.2.2.map jo))
  ∃ hT : tgt.algebra = T,
    let toCompletion (x : T) : degreewiseBulkCoordinateCompletion q :=
      (hT.symm.trans tgt.algebra_eq) ▸ x
    let project (w : ℤ) (N : ℕ) (x : degreewiseBulkCoordinateCompletion q) :=
      (q.quotientTower w).limπ N (degreewiseCompletionComponent q x w)
    (∀ (w : ℤ) (x : Bcenter), x ∈ src.1.2.2 w →
      ∀ v : ℤ, v ≠ w → degreewiseCompletionComponent q (toCompletion (F x)) v = 0) ∧
    (∀ (x : Bcenter) (w : ℤ) (N : ℕ), ∃ s : Finset Index,
      ∀ t : Finset Index, s ⊆ t →
        project w N (toCompletion (F x)) = project w N
          (degreewiseCompletionCanonicalMap q (∑ m ∈ t, coeff m x • monomial m)))


end

end HodgeAtoms
