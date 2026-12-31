module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.prism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.generic_heights

/-!
# Heights for finitely many prisms

For finitely many prisms whose generators carry labels from one set, heights which depend only on
the coordinate sum and the label can be chosen such that, for every admissible form, the tight
generators are linearly independent and the tight graph vectors lie in one cone.
-/

public section

namespace HodgeAtoms

open Filter

private theorem linearIndependent_congr_subtype {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : ι → V) {p q : ι → Prop} (h : ∀ j, p j ↔ q j)
    (hp : LinearIndependent ℝ fun j : {j // p j} => x j) :
    LinearIndependent ℝ fun j : {j // q j} => x j := by
  obtain rfl : p = q := funext fun j => propext (h j)
  exact hp

/-- Common heights `N * (sum of coordinates) + F (label)` for the generators of finitely many
prisms, with linearly independent tight generators and tight graph vectors in one cone. -/
theorem exists_prism_heights {C G : Type*} [Finite C] {A R : C → Type*} [∀ c, Finite (A c)]
    [∀ c, Fintype (R c)] [∀ c, DecidableEq (R c)] {u : ∀ c, A c → R c → ℝ}
    {S : ∀ c, Set (PointedCone ℝ (R c → ℝ))} {ψ : ∀ c, (R c → ℝ) → ℝ}
    (hS : ∀ c (v : R c → ℝ), 0 ≤ v → ∃ σ ∈ S c, v ∈ σ)
    (hu : ∀ c, ∀ σ ∈ S c, σ = PointedCone.hull ℝ (u c '' {a | u c a ∈ σ}))
    (hu0 : ∀ c a, 0 ≤ u c a)
    (hψ : ∀ c, ∀ σ ∈ S c, ∃ m : (R c → ℝ) →ₗ[ℝ] ℝ, ∀ v, 0 ≤ v →
      m v ≤ ψ c v ∧ (m v = ψ c v ↔ v ∈ σ))
    (hneg : ∀ c v, 0 ≤ v → v ≠ 0 → ψ c v < 0)
    (gl : ∀ c, A c ⊕ R c → G) (hgl : ∀ c, Function.Injective (gl c)) :
    ∃ (N : ℕ) (F : G → ℤ), ∀ (c : C) (m : (R c → ℝ) × ℝ →ₗ[ℝ] ℝ),
      (∀ j, m (Sum.elim (fun a => (u c a, ψ c (u c a))) (fun r => (Pi.single r 1, 0)) j) ≤
        Sum.elim (fun a => N * ∑ r, u c a r) (fun _ => 0) j + F (gl c j)) →
      LinearIndependent ℝ (fun j : {j // m (Sum.elim (fun a => (u c a, ψ c (u c a)))
          (fun r => (Pi.single r 1, 0)) j) =
            Sum.elim (fun a => N * ∑ r, u c a r) (fun _ => 0) j + F (gl c j)} =>
        (Sum.elim (fun a => (u c a, ψ c (u c a))) (fun r => (Pi.single r 1, 0)) j.1 :
          (R c → ℝ) × ℝ)) ∧
      ∃ σ ∈ S c, ∀ a, m (u c a, ψ c (u c a)) = N * ∑ r, u c a r + F (gl c (.inl a)) →
        u c a ∈ σ := by
  classical
  have := fun c => Fintype.ofFinite (A c)
  obtain ⟨F, hF⟩ := exists_generic_heights
    (fun c => (Sum.elim (fun a => (u c a, ψ c (u c a))) (fun r => (Pi.single r 1, 0)) :
      A c ⊕ R c → (R c → ℝ) × ℝ)) gl hgl
  have hev : ∀ᶠ N : ℕ in atTop, ∀ c : C, _ := Filter.eventually_all.2 fun c =>
    (hF c (Sum.elim (fun a => ∑ r, u c a r) fun _ => 0)).and
      (eventually_tight_graph_mem (hS c) (hu c) (hu0 c) (hψ c) (hneg c) fun j => F (gl c j))
  obtain ⟨N, hN⟩ := hev.exists
  have hω : ∀ c (j : A c ⊕ R c), (Sum.elim (fun a => (N : ℝ) * ∑ r, u c a r) (fun _ => 0) j : ℝ) =
      N * Sum.elim (fun a => ∑ r, u c a r) (fun _ => 0) j := by
    rintro c (a | r)
    · rfl
    · exact (mul_zero _).symm
  refine ⟨N, F, fun c m hm => ⟨?_, ?_⟩⟩
  · have hset : ∀ j : A c ⊕ R c, m (Sum.elim (fun a => (u c a, ψ c (u c a)))
        (fun r => (Pi.single r 1, 0)) j) =
          Sum.elim (fun a => N * ∑ r, u c a r) (fun _ => 0) j + F (gl c j) ↔
        m (Sum.elim (fun a => (u c a, ψ c (u c a))) (fun r => (Pi.single r 1, 0)) j) =
          N * Sum.elim (fun a => ∑ r, u c a r) (fun _ => 0) j + F (gl c j) := fun j => by
      rw [hω]
    exact linearIndependent_congr_subtype _ (fun j => (hset j).symm) ((hN c).1 m)
  · refine (hN c).2 m (fun a => hm (.inl a)) fun r => ?_
    exact (hm (.inr r)).trans_eq (zero_add _)

end HodgeAtoms
