module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_degree_ops
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_left_derivatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_parity

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The actual bulk and curve completion over the graded Laurent scalars, with its filtration
topology `degreewiseCompletionTopology` and its coordinates, carries the coefficient operators;
the same holds on any algebra equal to that completion, with the topology and coordinates carried
across. -/
@[blueprint "laurent_cone_bulk_operators_nonempty"]
theorem laurentConeBulkOperators_nonempty
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (hdata : data = @coneBulkGradedCompletion ℂ inferInstance
      laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2.2.1
      laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1 C inferInstance degC wt hwt d)
    (T : AlgCat.{0} ℂ)
    (hT : (degreewiseBulkCoordinateCompletion data.quotData : AlgCat.{0} ℂ) = T) :
    ∃ (τ : TopologicalSpace T) (z a : T) (Q : C → T) (b : {k : ℕ // 0 < k} → T),
      LaurentConeBulkCoordinatesOn degA laur C degC wt d data T τ z a Q b ∧
      Nonempty (@LaurentConeBulkOperators T _ _ τ C _ d z a Q b) := by
  subst hT
  letI := degreewiseCompletionTopology data.quotData
  have hdegRaw := laurentConeBulkDegreeOps_exists degA hdegA laur hlaur C degC wt hwt d data hdata
  obtain ⟨reflect, zEuler, curveDerivation, hdeg⟩ := hdegRaw
  have hparRaw := laurentConeBulkParity_exists degA laur C degC wt d data
  obtain ⟨σ, hpar⟩ := hparRaw
  have hbulkRaw := laurentConeBulkLeftDerivatives_exists degA hdegA laur hlaur C degC wt hwt
    d data hdata σ hpar.1 hpar.2.1 hpar.2.2.1 hpar.2.2.2
  obtain ⟨bulkDerivative, hbulk⟩ := hbulkRaw
  have hzG : (laurentConeBulkGenerators degA laur C degC wt d data).1 =
      laurentConeBulkScalar degA laur C degC wt d data
        (laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X)) := by
    have hs := laurentConeBulkScalar_apply degA laur C degC wt d data
      (laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X))
    rw [hs]
    unfold laurentConeBulkGenerators
    with_reducible rfl
  have haG : (laurentConeBulkGenerators degA laur C degC wt d data).2.1 =
      laurentConeBulkScalar degA laur C degC wt d data
        (laur.2.2.2.2.1.2.1 (LaurentPolynomial.T 1)) := by
    have hs := laurentConeBulkScalar_apply degA laur C degC wt d data
      (laur.2.2.2.2.1.2.1 (LaurentPolynomial.T 1))
    rw [hs]
    unfold laurentConeBulkGenerators
    with_reducible rfl
  have hz := hpar.2.1 (laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X))
  have hσz : σ (laurentConeBulkGenerators degA laur C degC wt d data).1 =
      (laurentConeBulkGenerators degA laur C degC wt d data).1 :=
    (congrArg σ hzG).trans (hz.trans hzG.symm)
  have ha := hpar.2.1 (laur.2.2.2.2.1.2.1 (LaurentPolynomial.T 1))
  have hσa : σ (laurentConeBulkGenerators degA laur C degC wt d data).2.1 =
      (laurentConeBulkGenerators degA laur C degC wt d data).2.1 :=
    (congrArg σ haG).trans (ha.trans haG.symm)
  have hcoord : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (degreewiseBulkCoordinateCompletion data.quotData : AlgCat.{0} ℂ)
      (degreewiseCompletionTopology data.quotData)
      (laurentConeBulkGenerators degA laur C degC wt d data).1 (laurentConeBulkGenerators degA laur C degC wt d data).2.1 (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 :=
    ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  refine ⟨degreewiseCompletionTopology data.quotData,
    (laurentConeBulkGenerators degA laur C degC wt d data).1,
    (laurentConeBulkGenerators degA laur C degC wt d data).2.1,
    (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1,
    (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2, ?_, ⟨?_⟩⟩
  · exact hcoord
  · refine {
      reflect := reflect
      reflect_continuous := hdeg.1
      reflect_z := hdeg.2.1
      reflect_a := hdeg.2.2.1
      reflect_Q := hdeg.2.2.2.1
      reflect_b := hdeg.2.2.2.2.1
      parity := σ
      parity_continuous := hpar.1
      parity_z := hσz
      parity_a := hσa
      parity_Q := hpar.2.2.1
      parity_b := hpar.2.2.2
      zEuler := zEuler
      zEuler_continuous := hdeg.2.2.2.2.2.2.1
      zEuler_mul := hdeg.2.2.2.2.2.2.2.1
      zEuler_z := hdeg.2.2.2.2.2.2.2.2.1
      zEuler_a := hdeg.2.2.2.2.2.2.2.2.2.1
      zEuler_Q := hdeg.2.2.2.2.2.2.2.2.2.2.1
      zEuler_b := hdeg.2.2.2.2.2.2.2.2.2.2.2.1
      bulkDerivative := bulkDerivative
      bulkDerivative_continuous := hbulk.1
      bulkDerivative_mul := hbulk.2.1
      bulkDerivative_z := hbulk.2.2.1
      bulkDerivative_a := hbulk.2.2.2.1
      bulkDerivative_Q := hbulk.2.2.2.2.1
      bulkDerivative_b := hbulk.2.2.2.2.2.1
      curveDerivation := curveDerivation
      curveDerivation_continuous := hdeg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      curveDerivation_mul := hdeg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      curveDerivation_z := hdeg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      curveDerivation_a := hdeg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      curveDerivation_Q := hdeg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      curveDerivation_b := hdeg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      actual := ?_ }
    refine ⟨degA, hdegA, laur, hlaur, degC, wt, hwt, data, hdata,
      laurentConeBulkScalar degA laur C degC wt d data,
      fun j k f => laur.2.2.2.2.1.2.2 j k f, rfl, ?_, HEq.rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact hcoord
    · exact hdeg.2.2.2.2.2.1
    · intro f
      exact hpar.2.1 f
    · exact hdeg.2.2.2.2.2.2.2.2.2.2.2.2.1
    · intro l f
      exact hbulk.2.2.2.2.2.2 l f
    · exact hdeg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end HodgeAtoms
