module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.monomial

public section

open scoped BigOperators

namespace HodgeAtoms

/-- Over a commutative target algebra `S`, the ordered monomial product over `s.sort (· ≤ ·)` in
`A` is paired in `G` with the unordered `Finset.prod` over `s` in `S`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.monomial_finset"]
theorem novikovGraph_monomial_finset
    {R A S label : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CommSemiring S] [Algebra R S] [LinearOrder label]
    (G : Subalgebra R (A × S))
    (u' : label → A) (img : label → S) (P : label → ℕ)
    (hu : ∀ t, (u' t, img t) ∈ G) (s : Finset label) :
    (((s.sort (· ≤ ·)).map (fun t => u' t ^ P t)).prod, ∏ t ∈ s, img t ^ P t) ∈ G := by
  have hlist := novikovGraph_monomial G u' img P hu (s.sort (· ≤ ·))
  have hprod : ((s.sort (· ≤ ·)).map (fun t => img t ^ P t)).prod =
      ∏ t ∈ s, img t ^ P t := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
    rfl
  rwa [hprod] at hlist

end HodgeAtoms
