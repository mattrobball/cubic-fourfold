module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.controlled_into_completion_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.level_lift_eq_zero_of_forall_limπ

public section
namespace HodgeAtoms
open BlowupCoefficientRings
open scoped TensorProduct

attribute [local irreducible] degreewiseBulkCoordinateCompletion

private theorem controlledConeBulkLift_step
  {R U : Type} [CommRing R] [AddCommGroup U] [Module R U] :
    ∀ {P Q : Type} [Ring P] [Ring Q] [Algebra R P] [Algebra R Q]
      {GP : ℤ → Submodule R P} {GQ : ℤ → Submodule R Q}
      {KP : ∀ w : ℤ, ℕ → Submodule R (GP w)} {KQ : ∀ w : ℤ, ℕ → Submodule R (GQ w)}
      {JP : ℕ → Ideal P} {JQ : ℕ → Ideal Q}
      {algP : ∀ a : R, algebraMap R P a ∈ GP 0}
      {algQ : ∀ a : R, algebraMap R Q a ∈ GQ 0}
      {mulP : ∀ u v (x : GP u) (y : GP v), (x : P) * y ∈ GP (u + v)}
      {mulQ : ∀ u v (x : GQ u) (y : GQ v), (x : Q) * y ∈ GQ (u + v)}
      (sQ : QuotientComponentProductData GP KP JP algP mulP)
      (tQ : QuotientComponentProductData GQ KQ JQ algQ mulQ)
      (φ : P →ₐ[R] degreewiseBulkCoordinateCompletion tQ)
      (hgraded : ∀ (w : ℤ) (p : GP w) (u : ℤ), u ≠ w →
        degreewiseCompletionComponent tQ (φ p.val) u = 0)
      (hcontrol : ∀ n : ℕ, ∃ m : ℕ, ∀ x ∈ JP m, ∀ w : ℤ,
        (tQ.quotientTower w).limπ n (degreewiseCompletionComponent tQ (φ x) w) = 0)
      {ι : Type} (lvl : ι → ℕ) (f : ∀ i : ι, Q →ₗ[R] U)
      (hf : ∀ i x, x ∈ JQ (lvl i) → f i x = 0)
      (C' : Set (degreewiseBulkCoordinateCompletion tQ))
      (hC' : ∀ z : degreewiseBulkCoordinateCompletion tQ,
        (∀ i, ∃ y ∈ C',
          degreewiseCompletionLevelLift tQ (lvl i) (f i) (hf i) z =
            degreewiseCompletionLevelLift tQ (lvl i) (f i) (hf i) y) → z ∈ C')
      (hrange' : Set.range φ ⊆ C'),
      ∃ σ : degreewiseBulkCoordinateCompletion sQ →ₐ[R] degreewiseBulkCoordinateCompletion tQ,
        (∀ p : P, σ (degreewiseCompletionCanonicalMap sQ p) = φ p) ∧
        (∀ n : ℕ, ∃ m : ℕ, ∀ x : degreewiseBulkCoordinateCompletion sQ,
          (∀ w : ℤ, (sQ.quotientTower w).limπ m (degreewiseCompletionComponent sQ x w) = 0) →
          ∀ w : ℤ, (tQ.quotientTower w).limπ n (degreewiseCompletionComponent tQ (σ x) w) = 0) ∧
        ∀ x : degreewiseBulkCoordinateCompletion sQ, σ x ∈ C' := by
  intro P Q _ _ _ _ GP GQ KP KQ JP JQ algP algQ mulP mulQ sQ tQ φ hgraded hcontrol
    ι lvl f hf C' hC' hrange'
  obtain ⟨σ, hext, hcont, happrox⟩ := controlledIntoCompletionAlgHom sQ tQ φ hgraded hcontrol
  refine ⟨σ, hext, hcont, fun x => hC' (σ x) fun i => ?_⟩
  obtain ⟨p, hp⟩ := happrox x (lvl i)
  refine ⟨φ p, hrange' ⟨p, rfl⟩, ?_⟩
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact degreewiseCompletionLevelLift_eq_zero_of_forall_limπ tQ (f i) (hf i) (σ x - φ p) hp


/-- The universal property for a graded map into an already completed target.
A coefficientwise closed set containing the polynomial image contains the lifted image. -/
@[blueprint "controlled_cone_bulk_lift"]
theorem controlledConeBulkLift
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {U N : Type} [CommRing U] [Algebra R U] [AddCommMonoid N]
    {GU : ℤ → Submodule R U} {degN : N →+ ℤ} {wtN : N →+ ℝ}
    {d' : {a : ℕ // 0 < a} → ℕ}
    (tgt : ConeBulkCompletionData R U GU N degN wtN d') :
    let E := {a // Even (d a)}
    let O := {a // Odd (d a)}
    let B := MvPolynomial E R ⊗[R] ExteriorAlgebra R (O →₀ R)
    let T := (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] B
    ∀ e : T →ₐ[R] coneBulkCompletedAlgebra tgt,
      (∀ w (p : data.grading w) u, u ≠ w →
        degreewiseCompletionComponent tgt.quotData (e p.val) u = 0) →
      (∀ n, ∃ m, ∀ p ∈ data.J m, ConeBulkTruncationZero tgt n (e p)) →
      ∀ C : Set (degreewiseBulkCoordinateCompletion tgt.quotData),
      (∀ z : coneBulkCompletedAlgebra tgt,
        (∀ β ν, ∃ y ∈ C, coneBulkCoefficient tgt β ν z = coneBulkCoefficient tgt β ν y) → z ∈ C) →
      (Set.range e ⊆ C) →
      ∃ σ : coneBulkCompletedAlgebra data →ₐ[R] coneBulkCompletedAlgebra tgt,
        (∀ p, σ (degreewiseCompletionCanonicalMap data.quotData p) = e p) ∧
        (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x → ConeBulkTruncationZero tgt n (σ x)) ∧
        ∀ x : coneBulkCompletedAlgebra data, σ x ∈ C := by
  intro E O B T e hdeg hctrl C hC hrange
  have hctrl' : ∀ n, ∃ m, ∀ p ∈ data.J m, ∀ w,
      (tgt.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent tgt.quotData (e p) w) = 0 :=
    fun n =>
      let ⟨m, hm⟩ := hctrl n
      ⟨m, fun p hp => fun w => coneBulkTruncationZero_component tgt n (e p) (hm p hp) w⟩
  have hC' : ∀ z : degreewiseBulkCoordinateCompletion tgt.quotData,
      (∀ i : N × (({a : {n : ℕ // 0 < n} // Even (d' a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d' a)}),
        ∃ y ∈ C,
          degreewiseCompletionLevelLift tgt.quotData (coneBulkCoefficientLevel wtN i.1 i.2)
            (coneTensorCoefficient (R := R) (S := U) (M := N) d' i.1 i.2)
            (coneTensorCoefficient_eq_zero_of_mem tgt i.1 i.2) z =
          degreewiseCompletionLevelLift tgt.quotData (coneBulkCoefficientLevel wtN i.1 i.2)
            (coneTensorCoefficient (R := R) (S := U) (M := N) d' i.1 i.2)
            (coneTensorCoefficient_eq_zero_of_mem tgt i.1 i.2) y) → z ∈ C :=
    by
      intro z hz
      apply hC z
      intro β ν
      obtain ⟨y, hy, heq⟩ := hz (β, ν)
      refine ⟨y, hy, ?_⟩
      simpa only [coneBulkCoefficient_eq_levelLift] using heq
  have hstep := controlledConeBulkLift_step data.quotData tgt.quotData e hdeg hctrl'
        (fun i : N × (({a : {n : ℕ // 0 < n} // Even (d' a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d' a)}) => coneBulkCoefficientLevel wtN i.1 i.2)
        (fun i => coneTensorCoefficient (R := R) (S := U) (M := N) d' i.1 i.2)
        (fun i => coneTensorCoefficient_eq_zero_of_mem tgt i.1 i.2)
        C hC' hrange
  obtain ⟨σ, hext, hcont, hmem⟩ := hstep
  refine ⟨σ, hext, ?_, hmem⟩
  intro n
  obtain ⟨m, hm⟩ := hcont n
  refine ⟨m, ?_⟩
  intro x hx
  apply coneBulkTruncationZero_of_components tgt n (σ x)
  apply hm x
  intro w
  exact coneBulkTruncationZero_component data m x hx w

end HodgeAtoms
