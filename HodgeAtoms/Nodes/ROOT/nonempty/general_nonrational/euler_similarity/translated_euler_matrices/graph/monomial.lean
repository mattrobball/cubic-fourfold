module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

public section

namespace HodgeAtoms

/-- A subalgebra of a product contains every ordered monomial product whose factor pairs lie in
the subalgebra. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.monomial"]
theorem novikovGraph_monomial
    {R A S label : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring S] [Algebra R S]
    (G : Subalgebra R (A × S))
    (u' : label → A) (img : label → S) (P : label → ℕ)
    (hu : ∀ t, (u' t, img t) ∈ G) (l : List label) :
    ((l.map (fun t => u' t ^ P t)).prod, (l.map (fun t => img t ^ P t)).prod) ∈ G := by
  induction l with
  | nil =>
    exact G.one_mem
  | cons a tl ih =>
    have h1 : (u' a ^ P a, img a ^ P a) ∈ G := by
      change (u' a, img a) ^ P a ∈ G
      exact G.pow_mem (hu a) (P a)
    have h2 : (u' a ^ P a * (tl.map (fun t => u' t ^ P t)).prod,
        img a ^ P a * (tl.map (fun t => img t ^ P t)).prod) ∈ G :=
      G.mul_mem h1 ih
    simpa [List.map_cons, List.prod_cons] using h2

end HodgeAtoms
