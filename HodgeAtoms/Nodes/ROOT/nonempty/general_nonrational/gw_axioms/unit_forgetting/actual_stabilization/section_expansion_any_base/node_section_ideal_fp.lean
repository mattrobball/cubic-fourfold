module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_syzygy
public import Mathlib.Algebra.Module.FinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_syzygy.api
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

open Polynomial

namespace HodgeAtoms

/-- The ideal of the centred section has two relations over the node ring,
without a Noetherian assumption on the base. -/
theorem nodeSectionIdeal_finitePresentation {A B : Type*} [CommRing A] [CommRing B]
    (a b : A) (q : A[X][X] →+* B) (hq : Function.Surjective q)
    (hker : RingHom.ker q = Ideal.span {nodeSectionEquation a b}) :
    Module.FinitePresentation B ↥(Ideal.span ({q (C (X - C a)), q X} : Set B)) := by
  let x := q (C (X - C a))
  let y := q X
  let v := q (X + C (C b))
  let α := q (C (C a))
  let I : Ideal B := Ideal.span {x, y}
  let f : B × B →ₗ[B] I :=
    (LinearMap.toSpanSingleton B I ⟨x, Ideal.subset_span (Set.mem_insert _ _)⟩).coprod
      (LinearMap.toSpanSingleton B I ⟨y, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩)
  have hf (p : B × B) : (f p : B) = p.1 * x + p.2 * y := rfl
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨s, t, h⟩ := Ideal.mem_span_pair.mp z.property
    exact ⟨(s, t), Subtype.ext ((hf _).trans h)⟩
  have vanish (p : B × B) : p ∈ LinearMap.ker f ↔ p.1 * x + p.2 * y = 0 := by
    rw [LinearMap.mem_ker, ← hf]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have eqn : x * v + α * y = 0 := by
    have he : nodeSectionEquation a b ∈ RingHom.ker q := by
      rw [hker]
      exact Ideal.subset_span rfl
    rw [RingHom.mem_ker, nodeSectionEquation_def, map_add, map_mul, map_mul] at he
    exact he
  apply Module.finitePresentation_of_surjective f surj
  have hh : LinearMap.ker f = Submodule.span B ({(y, -x), (v, α)} : Set (B × B)) := by
    apply le_antisymm
    · rintro ⟨s, t⟩ h
      obtain ⟨s, rfl⟩ := hq s
      obtain ⟨t, rfl⟩ := hq t
      have h0 : s * C (X - C a) + t * X ∈ RingHom.ker q := by
        rw [RingHom.mem_ker, map_add, map_mul, map_mul]
        exact (vanish _).mp h
      rw [hker, Ideal.mem_span_singleton'] at h0
      obtain ⟨k, hk⟩ := h0
      rw [nodeSectionEquation_def] at hk
      let P := k * C (C a) - t
      let Q := s - k * (X + C (C b))
      have hPQ : P * X = Q * C (X - C a) := by
        dsimp only [P, Q]
        linear_combination hk
      have hconst : Q.coeff 0 * (X - C a) = 0 := by
        have h' := congrArg (fun r : A[X][X] => r.coeff 0) hPQ
        simpa [Polynomial.mul_coeff_zero, -map_sub] using h'.symm
      obtain ⟨m, hm⟩ := Polynomial.X_dvd_iff.mpr ((monic_X_sub_C a).mul_left_eq_zero_iff.mp hconst)
      have hm' : P = m * C (X - C a) := by
        apply (monic_X (R := A[X])).isRegular.right
        change P * X = m * C (X - C a) * X
        rw [hPQ, hm]
        ring
      apply Submodule.mem_span_pair.mpr
      refine ⟨q m, q k, Prod.ext ?_ ?_⟩
      · change q m * q X + q k * q (X + C (C b)) = q s
        rw [← map_mul, ← map_mul, ← map_add]
        dsimp only [Q] at hm
        exact congrArg q (by linear_combination -hm)
      · change q m * (-q (C (X - C a))) + q k * q (C (C a)) = q t
        rw [← map_neg, ← map_mul, ← map_mul, ← map_add]
        dsimp only [P] at hm'
        exact congrArg q (by linear_combination hm')
    · rw [Submodule.span_le]
      intro z hz
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact (vanish _).mpr (by change y * x + -x * y = 0; ring)
      · exact (vanish _).mpr (by change v * x + α * y = 0; rw [mul_comm v, eqn])
  rw [hh]
  exact Submodule.fg_span (Set.Finite.insert _ (Set.finite_singleton _))

end HodgeAtoms
