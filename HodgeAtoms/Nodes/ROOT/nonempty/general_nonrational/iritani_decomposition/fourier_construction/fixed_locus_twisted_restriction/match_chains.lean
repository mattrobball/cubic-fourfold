module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.LinearAlgebra.BilinearMap

public section
namespace HodgeAtoms

variable {R X Y Z D I J : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z] [AddCommGroup D] [Module R D]

/-- Matching tests propagate from generators to the entire algebra of paired operators. -/
theorem bigJFixed_match_chain (z : I → Z) (x : I → X)
    (s : Set (Module.End R Z × Module.End R X))
    (hs : ∀ a ∈ s, ∀ i, ∃ j, a.1 (z i) = z j ∧ a.2 (x i) = x j)
    (a : Module.End R Z × Module.End R X) (ha : a ∈ Algebra.adjoin R s)
    (t : Z →ₗ[R] D) (u : X →ₗ[R] D) (h : ∀ i, t (z i) = u (x i)) :
    ∀ i, t (a.1 (z i)) = u (a.2 (x i)) := by
  induction ha using Algebra.adjoin_induction generalizing t u with
  | mem a ha =>
    intro i
    obtain ⟨j, e, f⟩ := hs a ha i
    rw [e, f, h]
  | algebraMap r =>
    intro i
    change t (r • z i) = u (r • x i)
    rw [map_smul, map_smul, h]
  | add a b _ _ ih jh =>
    intro i
    change t (a.1 (z i) + b.1 (z i)) = u (a.2 (x i) + b.2 (x i))
    rw [map_add, map_add, ih t u h, jh t u h]
  | mul a b _ _ ih jh =>
    exact jh (t.comp a.1) (u.comp a.2) (ih t u h)

/-- Separate ordered chains acting on the two factors of a matched class.
The test only has to factor on the original homogeneous generators. -/
theorem bigJFixed_match_chains (z : I → J → Z) (x : I → X) (y : J → Y)
    (s : Set (Module.End R Z × Module.End R X))
    (q : Set (Module.End R Z × Module.End R Y))
    (hs : ∀ a ∈ s, ∀ i j, ∃ k, a.1 (z i j) = z k j ∧ a.2 (x i) = x k)
    (hq : ∀ b ∈ q, ∀ i j, ∃ k, b.1 (z i j) = z i k ∧ b.2 (y j) = y k)
    (a : Module.End R Z × Module.End R X) (ha : a ∈ Algebra.adjoin R s)
    (b : Module.End R Z × Module.End R Y) (hb : b ∈ Algebra.adjoin R q)
    (t : Z →ₗ[R] D) (u : X →ₗ[R] Y →ₗ[R] D)
    (h : ∀ i j, t (z i j) = u (x i) (y j)) (i : I) (j : J) :
    t (a.1 (b.1 (z i j))) = u (a.2 (x i)) (b.2 (y j)) := by
  refine bigJFixed_match_chain (z i) y q (fun c hc => hq c hc i) b hb
    (t.comp a.1) (u (a.2 (x i))) ?_ j
  intro l
  exact bigJFixed_match_chain (fun k => z k l) x s (fun c hc k => hs c hc k l)
    a ha t (u.flip (y l)) (fun k => h k l) i

end HodgeAtoms
