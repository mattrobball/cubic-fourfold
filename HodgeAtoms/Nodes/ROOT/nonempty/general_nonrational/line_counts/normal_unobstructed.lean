module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.normal_unobstructed_pencil_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.normal_unobstructed_cubic_span

@[expose] public section

namespace HodgeAtoms

/-- Polynomial form of the normal-sequence step on the line: from four basepoint-free
binary quadrics, two linear combinations can be chosen with no common nonzero root,
and their multiples by linear forms span the binary cubics. The three-step normal
sequence, the bundle description, and the cohomology and stable-map conclusions are
not part of this polynomial statement. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.normal_unobstructed"]
theorem normalUnobstructed
    (q : Fin 4 → MvPolynomial (Fin 2) ℂ)
    (hq : ∀ i, (q i).IsHomogeneous 2)
    (hbase : ∀ s t : ℂ, (s, t) ≠ (0, 0) →
      ∃ i, MvPolynomial.eval (fun k => if k = 0 then s else t) (q i) ≠ 0) :
    ∃ a b : Fin 4 → ℂ,
      (∀ s t : ℂ, (s, t) ≠ (0, 0) →
        MvPolynomial.eval (fun k => if k = 0 then s else t)
            (∑ k, MvPolynomial.C (a k) * q k) ≠ 0 ∨
          MvPolynomial.eval (fun k => if k = 0 then s else t)
            (∑ k, MvPolynomial.C (b k) * q k) ≠ 0) ∧
      (∀ p : MvPolynomial (Fin 2) ℂ, p.IsHomogeneous 3 →
        ∃ l₁ l₂ : MvPolynomial (Fin 2) ℂ,
          l₁.IsHomogeneous 1 ∧ l₂.IsHomogeneous 1 ∧
            p = l₁ * (∑ k, MvPolynomial.C (a k) * q k) +
              l₂ * (∑ k, MvPolynomial.C (b k) * q k)) := by
  classical
  obtain ⟨a, b, hpencil⟩ := normalUnobstructedPencilExists q hq hbase
  refine ⟨a, b, hpencil, ?_⟩
  intro p hp
  have hA : (∑ k, MvPolynomial.C (a k) * q k).IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ
      (fun k => MvPolynomial.C (a k) * q k) 2 (by
        intro k hk
        exact (hq k).C_mul (a k))
  have hB : (∑ k, MvPolynomial.C (b k) * q k).IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ
      (fun k => MvPolynomial.C (b k) * q k) 2 (by
        intro k hk
        exact (hq k).C_mul (b k))
  exact binaryQuadraticCubicSpan
    (∑ k, MvPolynomial.C (a k) * q k)
    (∑ k, MvPolynomial.C (b k) * q k)
    hA hB
    hpencil p hp

end HodgeAtoms
