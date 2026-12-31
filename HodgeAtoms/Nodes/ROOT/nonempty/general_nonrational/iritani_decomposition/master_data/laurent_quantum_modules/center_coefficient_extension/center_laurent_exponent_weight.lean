module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_exponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api

public section

open scoped BigOperators

namespace HodgeAtoms

/-- The signed exponent weight is `2k` plus the bulk bidegree, and the bulk
bidegree first component is unchanged under degree-matching embeddings. -/
@[blueprint "center_laurent_exponent_weight"]
theorem centerLaurentExponentWeight {M : Type*} {L : ℕ} (e : Fin L → ℕ)
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)})) :
    Finsupp.weight (fun i : WithBot (Fin L) =>
        Option.elim i 2 (fun k => 2 - (e k : ℤ))) (zBulkSignedExponent e m)
      = 2 * (m.1.1 : ℤ) + (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1 ∧
    ∀ {ι : Type*} [LinearOrder ι] (d : ι → ℕ)
      (je : {i : Fin L // Even (e i)} ↪ {a : ι // Even (d a)})
      (jo : {i : Fin L // Odd (e i)} ↪ {a : ι // Odd (d a)}),
      (∀ i, d (je i).1 = e i.1) → (∀ i, d (jo i).1 = e i.1) →
      (CountableSuperPolynomialAlgebra.monomialBidegree d
        (m.2.1.embDomain je, m.2.2.map jo)).1
        = (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1 := by
  refine ⟨?_, ?_⟩
  · have hbot : Option.elim (⊥ : WithBot (Fin L)) 2
        (fun k => 2 - (e k : ℤ)) = 2 := rfl
    have hcoe : ∀ k : Fin L, Option.elim (↑k : WithBot (Fin L)) 2
        (fun k => 2 - (e k : ℤ)) = 2 - (e k : ℤ) := fun k => rfl
    have hemb : ∀ a : {i : Fin L // Even (e i)},
        Option.elim ((⟨fun i => (i.1 : WithBot (Fin L)), fun _ _ h =>
          Subtype.ext (WithBot.coe_injective h)⟩ :
          {i : Fin L // Even (e i)} ↪ WithBot (Fin L)) a) 2
          (fun k => 2 - (e k : ℤ)) = 2 - (e a.1 : ℤ) := fun a => rfl
    rw [zBulkSignedExponent_def, CountableSuperPolynomialAlgebra.monomialBidegree_def,
      map_add, map_add, map_sum]
    simp only [Finsupp.weight_single]
    rw [Finsupp.weight_apply, Finsupp.sum_embDomain]
    simp only [hbot, hcoe, hemb, one_smul, nsmul_eq_mul]
    ring
  · intro ι _ d je jo hde hdo
    rw [CountableSuperPolynomialAlgebra.monomialBidegree_def,
      CountableSuperPolynomialAlgebra.monomialBidegree_def,
      Finsupp.sum_embDomain, Finset.sum_map]
    simp only [hde, hdo]

end HodgeAtoms
