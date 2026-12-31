module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_two_point_integral_curve.irreducible_curve_through_points.exists_ne_bot_prime_le_of_one_lt.exists_nonzero_element_with_prime_radical_through_finite_maximals

public section

universe u

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_two_point_integral_curve.irreducible_curve_through_points.exists_ne_bot_prime_le_of_one_lt"]
theorem exists_ne_bot_prime_le_of_one_lt
    {B : Type u} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (P Q : Ideal B) [P.IsMaximal] [Q.IsMaximal]
    (hdim : 1 < ringKrullDim B) :
    ∃ r : Ideal B, r.IsPrime ∧ r ≠ ⊥ ∧ r ≤ P ∧ r ≤ Q := by
  classical
  obtain ⟨f, hf, hmem, hprime⟩ :=
    exists_nonzero_element_with_prime_radical_through_finite_maximals hdim {P, Q}
      (by
        intro I hI
        rcases Finset.mem_insert.mp hI with rfl | hI
        · infer_instance
        · rw [Finset.mem_singleton.mp hI]
          infer_instance)
  have hle : ∀ I : Ideal B, I.IsPrime → f ∈ I → (Ideal.span ({f} : Set B)).radical ≤ I :=
    fun I hI hfI => hI.radical_le_iff.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hfI)
  refine ⟨(Ideal.span ({f} : Set B)).radical, hprime, ?_, ?_, ?_⟩
  · intro hbot
    have hfr : f ∈ (Ideal.span ({f} : Set B)).radical :=
      Ideal.le_radical (Ideal.mem_span_singleton_self f)
    rw [hbot] at hfr
    exact hf hfr
  · exact hle P inferInstance (hmem P (by simp))
  · exact hle Q inferInstance (hmem Q (by simp))
