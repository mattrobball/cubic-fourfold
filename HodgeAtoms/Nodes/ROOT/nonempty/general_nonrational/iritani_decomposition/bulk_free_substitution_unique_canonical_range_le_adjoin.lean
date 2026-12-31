module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.cone_bulk_polynomial_generators_adjoin

public section

namespace HodgeAtoms

open BlowupCoefficientRings

open scoped TensorProduct

@[blueprint "HodgeAtoms.bulkFreeSubstitutionCanonicalRangeLeAdjoin"]
theorem bulkFreeSubstitutionCanonicalRangeLeAdjoin
    (R : Type) [CommRing R]
    (S : Type) [CommRing S] [Algebra R S]
    (GS : ℤ → Submodule R S)
    (M : Type) [AddCommMonoid M]
    (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {k : ℕ // 0 < k} → ℕ)
    (data : ConeBulkCompletionData R S GS M degM wt d) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let SuperPoly : Type := TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
    let coeff : S → (degreewiseBulkCoordinateCompletion data.quotData) :=
      fun s => degreewiseCompletionCanonicalMap data.quotData
        ((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly))
    let mon : M → (degreewiseBulkCoordinateCompletion data.quotData) :=
      fun c => degreewiseCompletionCanonicalMap data.quotData
        (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] (1 : SuperPoly))
    let bulk : ({k : ℕ // 0 < k}) → (degreewiseBulkCoordinateCompletion data.quotData) :=
      fun k => degreewiseCompletionCanonicalMap data.quotData
        (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k)
    Set.range (degreewiseCompletionCanonicalMap data.quotData) ⊆
      Algebra.adjoin R (Set.range coeff ∪ Set.range mon ∪ Set.range bulk) := by
  intro E O SuperPoly coeff mon bulk
  let C := AddMonoidAlgebra R M
  let P := TensorProduct R (TensorProduct R S C) SuperPoly
  let Ppoly := TensorProduct R (TensorProduct R (Polynomial R) C) SuperPoly
  let generators {A : Type} [Ring A] [Algebra R A] (can : P →ₐ[R] A) : Set A :=
    Set.range (fun s : S => can ((s ⊗ₜ[R] (1 : C)) ⊗ₜ[R] (1 : SuperPoly))) ∪
      Set.range (fun c : M =>
        can (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] (1 : SuperPoly))) ∪
      Set.range (fun k : {n : ℕ // 0 < n} =>
        can (((1 : S) ⊗ₜ[R] (1 : C)) ⊗ₜ[R] natBulkGenerator R d k))
  have range_le (A : Type) [Ring A] [Algebra R A] (can : P →ₐ[R] A) :
      Set.range can ⊆ Algebra.adjoin R (generators can) := by
    let T : Subalgebra R A := Algebra.adjoin R (generators can)
    have hcoeff (s : S) : can ((s ⊗ₜ[R] (1 : C)) ⊗ₜ[R] (1 : SuperPoly)) ∈ T := by
      exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨s, rfl⟩))
    have hmon (c : M) :
        can (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] (1 : SuperPoly)) ∈ T := by
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨c, rfl⟩))
    have hbulk (k : {n : ℕ // 0 < n}) :
        can (((1 : S) ⊗ₜ[R] (1 : C)) ⊗ₜ[R] natBulkGenerator R d k) ∈ T := by
      exact Algebra.subset_adjoin (Or.inr ⟨k, rfl⟩)
    let evaluateLeft : (Polynomial R ⊗[R] C) →ₐ[R] (S ⊗[R] C) :=
      Algebra.TensorProduct.map (Polynomial.aeval (1 : S)) (AlgHom.id R C)
    let evaluate : Ppoly →ₐ[R] P :=
      Algebra.TensorProduct.map evaluateLeft (AlgHom.id R SuperPoly)
    have hevaluate (p : Polynomial R) (m : C) (b : SuperPoly) :
        evaluate ((p ⊗ₜ[R] m) ⊗ₜ[R] b) = ((Polynomial.aeval (1 : S) p ⊗ₜ[R] m) ⊗ₜ[R] b) := by
      calc
        _ = evaluateLeft (p ⊗ₜ[R] m) ⊗ₜ[R] b :=
          Algebra.TensorProduct.map_tmul evaluateLeft (AlgHom.id R SuperPoly) (p ⊗ₜ[R] m) b
        _ = _ := congrArg (fun a : S ⊗[R] C => a ⊗ₜ[R] b)
          (Algebra.TensorProduct.map_tmul (Polynomial.aeval (1 : S)) (AlgHom.id R C) p m)
    let f := can.comp evaluate
    -- Evaluation at 1 sends each raw polynomial generator into the target adjoin.
    have hpoly : ∀ x : Ppoly, f x ∈ T := by
      have hgen : Algebra.adjoin R (coneBulkRawPolynomialGenerators R M d) ≤ T.comap f := by
        apply Algebra.adjoin_le
        intro x hx
        apply (Subalgebra.mem_comap T f x).2
        change can (evaluate x) ∈ T
        rw [coneBulkRawPolynomialGenerators.eq_def] at hx
        rcases hx with (hx | ⟨c, rfl⟩) | ⟨k, rfl⟩
        · obtain rfl := Set.mem_singleton_iff.mp hx
          rw [hevaluate, Polynomial.aeval_X]
          exact hcoeff 1
        · rw [hevaluate, Polynomial.aeval_one]
          exact hmon c
        · rw [hevaluate, Polynomial.aeval_one]
          exact hbulk k
      rw [coneBulkPolynomialGeneratorsAdjoin R M d] at hgen
      intro x
      exact hgen (Algebra.mem_top (R := R) (x := x))
    have hr (m : C) (b : SuperPoly) : can (((1 : S) ⊗ₜ[R] m) ⊗ₜ[R] b) ∈ T := by
      have hm := hpoly (((1 : Polynomial R) ⊗ₜ[R] m) ⊗ₜ[R] b)
      change can (evaluate (((1 : Polynomial R) ⊗ₜ[R] m) ⊗ₜ[R] b)) ∈ T at hm
      rwa [hevaluate, Polynomial.aeval_one] at hm
    rintro y ⟨x, rfl⟩
    change can x ∈ T
    induction x using TensorProduct.inductionOn with
    | tmul sm b =>
      induction sm using TensorProduct.inductionOn with
      | tmul s m =>
        have hfactor :
            ((s ⊗ₜ[R] (1 : C)) ⊗ₜ[R] (1 : SuperPoly)) *
              (((1 : S) ⊗ₜ[R] m) ⊗ₜ[R] b) = ((s ⊗ₜ[R] m) ⊗ₜ[R] b) := by
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [← hfactor, map_mul]
        exact T.mul_mem (hcoeff s) (hr m b)
      | add x₁ x₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul, map_add]
        exact T.add_mem h₁ h₂
    | add x₁ x₂ h₁ h₂ =>
      rw [map_add]
      exact T.add_mem h₁ h₂
  exact range_le _ (degreewiseCompletionCanonicalMap data.quotData)

end HodgeAtoms
