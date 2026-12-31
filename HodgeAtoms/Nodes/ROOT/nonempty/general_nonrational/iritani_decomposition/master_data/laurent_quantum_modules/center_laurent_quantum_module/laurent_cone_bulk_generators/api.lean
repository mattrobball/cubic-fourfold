module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api

/-! API for `laurentConeBulkGenerators`: each generator is the canonical image of its pure
tensor. Users rewrite with these lemmas instead of unfolding the generators (which makes Lean
compare against, and unfold, `degreewiseCompletionCanonicalMap`). -/

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The curve generator `Q_c` of `laurentConeBulkGenerators` is the canonical image of
`(1 ⊗ [c]) ⊗ 1`. Proved by reducing the tuple only, never by unfolding the
canonical map. -/
theorem laurentConeBulkGenerators_curve
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) (c : C) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c =
      degreewiseCompletionCanonicalMap data.quotData
        (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1) := by
  unfold laurentConeBulkGenerators
  with_reducible rfl

set_option cleanup.letToHave false in
/-- The bulk generator `b_k` of `laurentConeBulkGenerators` is the canonical image of
`(1 ⊗ 1) ⊗ b_k`. -/
theorem laurentConeBulkGenerators_bulk
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) (k : {k : ℕ // 0 < k}) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k =
      degreewiseCompletionCanonicalMap data.quotData
        (((1 : laur.1) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k) := by
  unfold laurentConeBulkGenerators
  with_reducible rfl

set_option cleanup.letToHave false in
/-- The `z` generator of `laurentConeBulkGenerators` is the canonical image of
`(z ⊗ 1) ⊗ 1`, and the `a` generator is the canonical image of `(a ⊗ 1) ⊗ 1`.
Proved by reducing the tuple only, never by unfolding the canonical map. -/
theorem laurentConeBulkGenerators_z_a
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (laurentConeBulkGenerators degA laur C degC wt d data).1 =
      degreewiseCompletionCanonicalMap data.quotData
        (((laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X)) ⊗ₜ[ℂ]
          (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) ∧
    (laurentConeBulkGenerators degA laur C degC wt d data).2.1 =
      degreewiseCompletionCanonicalMap data.quotData
        (((laur.2.2.2.2.1.2.1 (LaurentPolynomial.T 1)) ⊗ₜ[ℂ]
          (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) := by
  unfold laurentConeBulkGenerators
  refine ⟨?_, ?_⟩ <;> with_reducible rfl

set_option cleanup.letToHave false in
/-- Joint presentation identity: the pair `(laurentConeBulkGenerators …,
laurentConeBulkScalar …)` is the explicit tuple built from
`s₀ f = ι ((f ⊗ 1) ⊗ 1)`, namely `((s₀ z₀, s₀ a₀, Q₀, b₀), s₀)`. Proved
componentwise from the generator API lemmas above and
`laurentConeBulkScalar_apply` by `funext`; no lift or continuity is involved. -/
theorem laurentConeBulkGenerators_scalar_pair
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (laurentConeBulkGenerators degA laur C degC wt d data,
      laurentConeBulkScalar degA laur C degC wt d data) =
    ((degreewiseCompletionCanonicalMap data.quotData
        (((laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X)) ⊗ₜ[ℂ]
          (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1),
      degreewiseCompletionCanonicalMap data.quotData
        (((laur.2.2.2.2.1.2.1 (LaurentPolynomial.T 1)) ⊗ₜ[ℂ]
          (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1),
      fun c => degreewiseCompletionCanonicalMap data.quotData
        (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1),
      fun k => degreewiseCompletionCanonicalMap data.quotData
        (((1 : laur.1) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)),
     fun f => degreewiseCompletionCanonicalMap data.quotData
        ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)) := by
  obtain ⟨hz, ha⟩ := laurentConeBulkGenerators_z_a degA laur C degC wt d data
  refine Prod.ext ?_ ?_
  · exact Prod.ext hz (Prod.ext ha (Prod.ext
      (funext (fun c => laurentConeBulkGenerators_curve degA laur C degC wt d data c))
      (funext (fun k => laurentConeBulkGenerators_bulk degA laur C degC wt d data k))))
  · funext f
    exact laurentConeBulkScalar_apply degA laur C degC wt d data f

end HodgeAtoms
