module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.laurent_plus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.scales

public section

open scoped TensorProduct DirectSum BigOperators

namespace HodgeAtoms

open BlowupCoefficientRings
open HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing

/-- Generic uniqueness of the projection through coefficient-supported scalar extension. -/
theorem pi_comp_sigma_eq_id_gen
    {R0 A : Type*} [CommRing R0] [Ring A] [Algebra ℂ R0] [Algebra ℂ A]
    {M B : Type*} [DecidableEq M] [DecidableEq B]
    (coeff : M → B → A →ₗ[ℂ] R0) (β0 : M) (ν0 : B)
    (σ : R0 →+* A) (π : A →+* R0)
    (hσ : ∀ β ν x, coeff β ν (σ x) = if β = β0 ∧ ν = ν0 then x else 0)
    (hπ : ∀ x, π x = coeff β0 ν0 x) :
    π.comp σ = RingHom.id R0 := by
  ext x
  rw [RingHom.comp_apply, hπ, hσ]
  simp

/-- Membership in a graded piece from the coefficient-degree law on a bethe presentation. -/
theorem sigma_mem_grading_gen
    {R0 A : Type*} [CommRing R0] [Ring A] [Algebra ℂ R0] [Algebra ℂ A]
    {G : ℤ → Submodule ℂ R0}
    {M B : Type*} [AddCommMonoid M] [DecidableEq M]
    [DecidableEq B]
    (grading : ℤ × ZMod 2 → Submodule ℤ A) [GradedRing grading]
    (curveDegree : M →+ ℤ) (bulkDegree : B → ℤ) (bulkParity : B → ZMod 2)
    (coeff : M → B → A →ₗ[ℂ] R0)
    (coeff0 : ℕ → ℤ → R0 →ₗ[ℂ] ℂ)
    (du : ℤ)
    (hcoeffdeg : ∀ {d : ℤ} {s : R0}, s ∈ G d → ∀ j k,
      coeff0 j k s ≠ 0 → 2 * (j : ℤ) + k * du = d)
    (hgrading : ∀ (w : ℤ × ZMod 2) (x : A), x ∈ grading w ↔
      ∀ (β : M) (ν : B) (z : ℕ) (k : ℤ),
        coeff0 z k (coeff β ν x) ≠ 0 →
          curveDegree β + bulkDegree ν + 2 * (z : ℤ) + k * du = w.1 ∧
            bulkParity ν = w.2)
    {M0 : M} {B0 : B} (hM0 : curveDegree M0 = 0) (hB0 : bulkDegree B0 = 0)
    (hP0 : bulkParity B0 = 0)
    (σ : R0 →+* A)
    (hσ : ∀ (β : M) (ν : B) (x : R0),
      coeff β ν (σ x) = if β = M0 ∧ ν = B0 then x else 0)
    {d : ℤ} {x : R0} (hx : x ∈ G d) :
    σ x ∈ grading (d, 0) := by
  classical
  rw [hgrading]
  intro β ν z k hne
  rw [hσ β ν x] at hne
  by_cases h : β = M0 ∧ ν = B0
  · rw [if_pos h] at hne
    have hdeg' := hcoeffdeg hx z k hne
    refine ⟨?_, ?_⟩
    · rw [h.1, h.2, hM0, hB0]
      simpa using hdeg'
    · rw [h.2, hP0]
  · rw [if_neg h] at hne
    simp at hne

/-- Coefficient separation transported across a presentation equality. -/
theorem coeff_separation_gen
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {degA : ℤ}
    {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G)
    (coeff0 : ℕ → ℤ → K0 →ₗ[ℂ] ℂ) (hcoeff0 : coeff0 = p.coefficient)
    (s : K0) (hs : ∀ j k, coeff0 j k s = 0) : s = 0 := by
  apply p.eq_zero_of_coefficient s
  intro j k
  rw [← hcoeff0]
  exact hs j k

/-- Degree of a nonzero coefficient of a homogeneous Laurent scalar, with the local degree
notation `degA` and `2 * j` normalized to the target convention. -/
theorem coeff_degree_gen
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {degA : ℤ}
    {G : ℤ → Submodule ℂ K0}
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G)
    (coeff0 : ℕ → ℤ → K0 →ₗ[ℂ] ℂ) (hcoeff0 : coeff0 = p.coefficient)
    {w : ℤ} {s : K0} (hs : s ∈ G w)
    {j : ℕ} {k : ℤ} (hne : coeff0 j k s ≠ 0) :
    2 * (j : ℤ) + k * degA = w := by
  have h := presentation_grading_degree_of_coefficient p hs (by rwa [hcoeff0] at hne)
  simpa [mul_comm] using h


/-- Shift arithmetic for source exceptional columns. -/
theorem sourceShift_inr_gen (r : ℕ) (l : Fin (r - 1)) (d : ℕ) :
    (d : ℤ) - ((2 * l.val + d + 2 : ℕ) : ℤ) =
      ((if Even (r : ℤ) then (1 : ℤ) else 2) * ((l.val : ℤ) + 1)) *
        (if Even (r : ℤ) then (-2 : ℤ) else -1) := by
  by_cases he : Even (r : ℤ)
  · simp [he]
    push_cast
    ring
  · simp [he]
    push_cast
    ring

/-- Shift arithmetic for center target branches. -/
theorem centerShift_inr_gen (r : ℕ) (hr : 2 ≤ r) (d : ℕ) :
    (d : ℤ) - ((d : ℤ) + (r : ℤ)) =
      centerAmplitudePower r hr * (if Even (r : ℤ) then (-2 : ℤ) else -1) := by
  rw [centerAmplitudePower_mul_du hr]
  ring

/-- Inverse shift arithmetic for source exceptional columns. -/
theorem sourceInvShift_inr_gen (r : ℕ) (l : Fin (r - 1)) (d : ℕ) :
    ((2 * l.val + d + 2 : ℕ) : ℤ) - (d : ℤ) =
      -(((if Even (r : ℤ) then (1 : ℤ) else 2) * ((l.val : ℤ) + 1)) *
        (if Even (r : ℤ) then (-2 : ℤ) else -1)) := by
  rw [← sourceShift_inr_gen r l d]
  ring

/-- Inverse shift arithmetic for center target branches. -/
theorem centerInvShift_inr_gen (r : ℕ) (hr : 2 ≤ r) (d : ℕ) :
    ((d : ℤ) + (r : ℤ)) - (d : ℤ) =
      -(centerAmplitudePower r hr * (if Even (r : ℤ) then (-2 : ℤ) else -1)) := by
  rw [← centerShift_inr_gen r hr d]
  ring

end HodgeAtoms
