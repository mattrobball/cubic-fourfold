module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

/-- The span condition on the filtration ideals of `ConeBulkCompletionData`: each `J n` is spanned
by the pure tensors `(s ⊗ m) ⊗ b` with `m` supported in weight at least `n + 1` or `b` in the
`n`-th bulk coordinate ideal. Stated with the same local abbreviations as the data. -/
abbrev ConeBulkCompletionPackage.FiltrationSpec
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommMonoid M] (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)
    (J : ℕ → Ideal (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))))) : Prop :=
  let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
  let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let SuperPoly : Type := TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
  let SM : Type := TensorProduct R S (AddMonoidAlgebra R M)
  let P : Type := TensorProduct R SM SuperPoly
  let FM : ℕ → Submodule R (AddMonoidAlgebra R M) :=
    fun n => AddMonoidAlgebra.supported R R {m : M | ((n + 1 : ℕ) : ℝ) ≤ wt m}
  let JB : ℕ → Ideal SuperPoly := (superPolyBulkFiltration R d).1
  ∀ n, (J n).restrictScalars R =
    Submodule.span R {p : P | ∃ (s : S) (m : AddMonoidAlgebra R M) (b : SuperPoly),
      p = (s ⊗ₜ[R] m) ⊗ₜ[R] b ∧ (m ∈ FM n ∨ b ∈ JB n)}

/-- The grading condition of `ConeBulkCompletionData`: `GS` is internal and `grading` is the
induced total-degree tensor-product grading. Stated with the same local abbreviations as the
data. -/
abbrev ConeBulkCompletionPackage.GradingSpec
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (d : {a : ℕ // 0 < a} → ℕ)
    (grading : ℤ → Submodule R (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))))) : Prop :=
  let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
  let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let SuperPoly : Type := TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  let GB : TauCeti.InternalGrading R SuperPoly ℤ :=
    ⟨fun w => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p),
     (superPolyBulkFiltration R d).2.1⟩
  ∃ (hS_int : DirectSum.IsInternal GS),
    grading = ((TauCeti.InternalGrading.tensorProduct ⟨GS, hS_int⟩ GM).tensorProduct GB).piece

/-- The fields of `ConeBulkCompletionData`, with the ring, algebra and monoid structures passed as
ordinary arguments so that the field accessors never search for instances (see
`ConeBulkCompletionData`). -/
structure ConeBulkCompletionPackage
    (R : Type) (instR : CommRing R) (S : Type) (instS : CommRing S) (instRS : Algebra R S)
    (GS : ℤ → Submodule R S) (M : Type) (instM : AddCommMonoid M) (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) : Type 1 where
  /-- The `ℤ`-grading on `P = (S ⊗_R R[M]) ⊗_R R[b]`. -/
  grading : ℤ → Submodule R (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))))
  /-- The joint curve-weight and bulk-coordinate filtration ideals on `P`. -/
  J : ℕ → Ideal (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))))
  /-- Scalars lie in degree `0` (for the tensor-product ring structure on `P`). -/
  alg_mem : ∀ a : R,
    @algebraMap R (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)))) _ (@Ring.toSemiring (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)))) Algebra.TensorProduct.instRing) _ a ∈ grading 0
  /-- The grading is multiplicative (for the tensor-product ring structure on `P`). -/
  hmul : letI : Ring (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)))) :=
      Algebra.TensorProduct.instRing
    ∀ u v (x : grading u) (y : grading v), (x : (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))))) * (y : (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))))) ∈ grading (u + v)
  /-- The homogeneous quotient and product data for `(P, grading, J)`. -/
  quotData : QuotientComponentProductData (R := R) (P := (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))))) grading
    (fun w n => ((J n).restrictScalars R).comap (grading w).subtype) J alg_mem hmul
  /-- The completed algebra. -/
  algebra : AlgCat R
  /-- The completed algebra is the degreewise completion of the quotient data. -/
  algebra_eq : algebra = degreewiseBulkCoordinateCompletion quotData
  /-- Each `J n` is spanned by the prescribed pure tensors. -/
  J_eq : ConeBulkCompletionPackage.FiltrationSpec R S M wt d J
  /-- `GS` is internal and `grading` is the induced total-degree tensor-product grading. -/
  grading_eq : ConeBulkCompletionPackage.GradingSpec R S GS M degM d grading

/-- Over a commutative base ring `R`, the quotient data and degreewise completed algebra for the
joint curve-weight and bulk-coordinate filtration on `(S ⊗_R R[M]) ⊗_R R[b]`. The displayed
conditions require `GS` to be an internal `ℤ`-grading of `S`, identify `grading` with the
induced total-degree internal tensor-product grading formed from `GS`, `AddMonoidAlgebra.gradeBy R degM`,
and the total integer grading on the countable superpolynomial algebra, and identify each
two-sided ideal `J n` with the span of the prescribed pure tensors (imposing the ideal-closure
condition on the weight filtration). The constructor below uses a unital multiplicative internal
grading on `S` and nonnegative weights on `M`, which are sufficient for these conditions.

The data are stored in the structure `ConeBulkCompletionPackage` with named fields
(`grading`, `J`, `alg_mem`, `hmul`, `quotData`, `algebra`, `algebra_eq`, `J_eq`, `grading_eq`).
This is a transparent abbreviation so that the instance arguments are found as usual here
while the field accessors take them implicitly. -/
@[blueprint "cone_bulk_completion_data"]
abbrev ConeBulkCompletionData
    (R : Type) [instR : CommRing R] (S : Type) [instS : CommRing S] [instRS : Algebra R S]
    (GS : ℤ → Submodule R S)
    (M : Type) [instM : AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) : Type 1 :=
  ConeBulkCompletionPackage R instR S instS instRS GS M instM degM wt d

end HodgeAtoms.BlowupCoefficientRings
