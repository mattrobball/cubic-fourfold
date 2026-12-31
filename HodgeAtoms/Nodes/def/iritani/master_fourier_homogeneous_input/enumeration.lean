module

public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import Mathlib.Data.Prod.Lex
import Mathlib.Basic.Denumerable
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.loop_degree

public section

namespace HodgeAtoms

/-- The bulk directions given by a homogeneous basis and a loop power can be numbered by the
positive integers, and the direction with a given number is homogeneous. -/
theorem exists_bulk_enumeration (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] [Nontrivial (BorelCohomologyRing Y ℂ)] (N : ℕ) :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing Y ℂ) := Module.compHom (BorelCohomologyRing Y ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) (BorelCohomologyRing Y ℂ)) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∃ e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a},
        ∀ a q, q ≠ degree (e.symm a).1 + 2 * (e.symm a).2 →
          (((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) q = 0 := by
  letI : Module (Polynomial ℂ) (BorelCohomologyRing Y ℂ) := Module.compHom (BorelCohomologyRing Y ℂ)
    (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  refine fun b degree hb => ?_
  obtain ⟨i0⟩ : Nonempty (Fin N) := b.index_nonempty
  haveI : Infinite (Fin N ×ₗ ℕ) :=
    Infinite.of_injective (fun n : ℕ => (⟨i0, n⟩ : Fin N ×ₗ ℕ))
      (fun a b hab => congrArg (fun z : Fin N ×ₗ ℕ => z.2) hab)
  haveI : Infinite {a : ℕ // 0 < a} :=
    Infinite.of_injective (fun n : ℕ => (⟨n + 1, Nat.succ_pos n⟩ : {a : ℕ // 0 < a}))
      (fun a b hab => Nat.succ_injective (congrArg Subtype.val hab))
  haveI : Countable (Fin N ×ₗ ℕ) := inferInstanceAs (Countable (Fin N × ℕ))
  obtain ⟨e⟩ : Nonempty ((Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a}) := nonempty_equiv_of_countable
  refine ⟨e, fun a q hq => ?_⟩
  obtain ⟨c, hc⟩ := borelLambda_pow_mul_component Y (b (e.symm a).1) (degree (e.symm a).1)
    (hb _) (e.symm a).2
  have h1 : ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1 =
      (borelLambda Y ℂ) ^ (e.symm a).2 * b (e.symm a).1 := by
    change Polynomial.aeval (borelLambda Y ℂ)
      ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) * b (e.symm a).1 = _
    rw [map_pow, Polynomial.aeval_X]
  rw [h1, hc]
  exact DirectSum.of_eq_of_ne (β := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type))
    _ q c hq

end HodgeAtoms
