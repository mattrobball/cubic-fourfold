module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.finite_sum
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- The ramification index is not zero. -/
theorem ramificationIndex_ne_zero_of_two_le (r : ℤ) (hr : 2 ≤ r) :
    ramificationIndex r hr ≠ 0 := by
  intro h
  have h1 := ramificationIndex_natCast r hr
  rw [h] at h1
  split_ifs at h1 <;> omega

/-- The coefficient reader of a Laurent completion presentation is its named projection. Stated
for a general presentation, so that comparing the two forms unfolds no construction. -/
theorem laurentCompletionPresentation_coefficient_projection {R : Type} [CommRing R]
    {degZ degA : ℤ} {K0 : Type} [CommRing K0] [Algebra R K0] {G : ℤ → Submodule R K0}
    (p : LaurentCompletionPresentation R degZ degA K0 G) : p.1.2.2 = p.coefficient :=
  rfl

/-- A target coefficient read along the substitution of the `S`-variable: if it is read from the
source cone coefficient over the substituted monomial, and each source coefficient is a finite sum
of terms over its curve classes, then it is the finite sum of the terms over all curve classes
substituted to the target monomial. -/
theorem coefficient_clause_of_substitution {NX : Type} [AddCommGroup NX] {s : ℕ} (hs : s ≠ 0)
    {CX : AddSubmonoid (NX × (Fin 3 → ℤ))} {D : Type*} {κ : D → CX} {q : NX × (Fin 3 → ℤ)}
    {k : ℤ} {g : D → ℂ} {V : ℂ} {R : CX → ℂ} {P : D → Prop} {Q : Prop}
    {iR : ∀ (c : CX) (δ : D), Decidable (κ δ = c ∧ Q)} {iP : ∀ δ, Decidable (P δ)}
    (h : (∀ c : CX, (blowupSubstitutionCoordinates NX s).1 c.1 = q →
          (blowupSubstitutionCoordinates NX s).2 c.1 = k → V = R c) ∧
      ((∀ c : CX, (blowupSubstitutionCoordinates NX s).1 c.1 = q →
          (blowupSubstitutionCoordinates NX s).2 c.1 ≠ k) → V = 0))
    (hP : ∀ δ, P δ ↔ ((blowupSubstitutionCoordinates NX s).1 (κ δ).1 = q ∧
      (blowupSubstitutionCoordinates NX s).2 (κ δ).1 = k) ∧ Q)
    (hR : ∀ c : CX, (Function.support fun δ => @ite ℂ (κ δ = c ∧ Q) (iR c δ) (g δ) 0).Finite ∧
      R c = ∑ᶠ δ, @ite ℂ (κ δ = c ∧ Q) (iR c δ) (g δ) 0) :
    (Function.support fun δ => @ite ℂ (P δ) (iP δ) (g δ) 0).Finite ∧
      V = ∑ᶠ δ, @ite ℂ (P δ) (iP δ) (g δ) 0 := by
  classical
  have key := finsum_of_injective_substitution κ
    (fun v : CX => ((blowupSubstitutionCoordinates NX s).1 v.1,
      (blowupSubstitutionCoordinates NX s).2 v.1))
    ((blowupSubstitutionCoordinates_injective NX s hs).comp Subtype.val_injective) (q, k)
    (fun δ => if Q then g δ else 0) V R
    (fun c hc => h.1 c (congrArg Prod.fst hc) (congrArg Prod.snd hc))
    (fun hc => h.2 fun c h1 h2 => hc c (Prod.ext h1 h2))
    (fun c => by
      have e : (fun δ => @ite ℂ (κ δ = c) (Classical.propDecidable _) (if Q then g δ else 0) 0) =
          fun δ => @ite ℂ (κ δ = c ∧ Q) (iR c δ) (g δ) 0 := by
        funext δ
        by_cases h1 : κ δ = c <;> by_cases h2 : Q <;> simp [h1, h2]
      rw [e]
      exact hR c)
  have e : (fun δ => @ite ℂ (P δ) (iP δ) (g δ) 0) =
      fun δ => @ite ℂ (((blowupSubstitutionCoordinates NX s).1 (κ δ).1,
          (blowupSubstitutionCoordinates NX s).2 (κ δ).1) = (q, k))
        (Classical.propDecidable _) (if Q then g δ else 0) 0 := by
    funext δ
    simp only [hP δ, Prod.mk.injEq]
    split_ifs <;> first | rfl | tauto
  rw [e]
  exact key

end HodgeAtoms
