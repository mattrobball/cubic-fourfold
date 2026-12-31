module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.SMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.center

public section

open scoped Classical

namespace HodgeAtoms

/-- A coordinate vector with polynomial entries, read as an input word with no loop variable, is a
finite combination of one-letter words; the same coefficients turn its frame sums into sums over
the letters. -/
@[blueprint "finite_frame_word_expansion"]
theorem exists_finsupp_frame_words {N : ℕ} (w : Fin N →₀ Polynomial ℂ) :
    ∃ x : (Fin N ×ₗ ℕ) →₀ ℂ,
      (∀ (M : Type) [AddCommGroup M] [Module ℂ M] (φ : Fin N ×ₗ ℕ → M),
        (w.sum fun i p => p.sum fun n a => a • φ (toLex (i, n))) = x.sum fun j c => c • φ j) ∧
      Finsupp.mapDomain (fun i => (i, (0 : ℕ))) w =
        ∑ j ∈ x.support, x j • Finsupp.single (j.1, (0 : ℕ)) (Polynomial.X ^ j.2 : Polynomial ℂ) := by
  obtain ⟨x, hx⟩ := exists_finsupp_frame_sum w
  refine ⟨x, hx, ?_⟩
  refine Eq.trans ?_ (hx _ fun j => Finsupp.single (j.1, (0 : ℕ)) (Polynomial.X ^ j.2 : Polynomial ℂ))
  refine Finsupp.sum_congr fun i _ => ?_
  have h : ∀ p : Polynomial ℂ, Finsupp.single (i, (0 : ℕ)) p =
      p.sum fun n a => a • Finsupp.single (i, (0 : ℕ)) (Polynomial.X ^ n : Polynomial ℂ) := by
    intro p
    conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq p]
    rw [Polynomial.sum_def, Polynomial.sum_def]
    refine (map_sum (Finsupp.singleAddHom (i, (0 : ℕ))) _ _).trans ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finsupp.smul_single, Polynomial.smul_eq_C_mul]
    rfl
  exact h (w i)

end HodgeAtoms
