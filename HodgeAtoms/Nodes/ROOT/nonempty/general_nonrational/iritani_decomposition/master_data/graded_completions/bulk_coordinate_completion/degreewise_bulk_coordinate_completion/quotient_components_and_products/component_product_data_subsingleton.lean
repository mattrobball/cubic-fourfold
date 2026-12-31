module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.quotient_components_and_products

public section

universe u v

namespace HodgeAtoms.QuotientComponentProductData

/-- The data of the quotient components and products of a filtered grading are unique: the maps
are fixed on the classes of representatives. -/
theorem subsingleton {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    (G : ℤ → Submodule R P) (K : ∀ w : ℤ, ℕ → Submodule R (G w)) (J : ℕ → Ideal P)
    (alg_mem : ∀ a : R, algebraMap R P a ∈ G 0)
    (hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)) :
    Subsingleton (QuotientComponentProductData G K J alg_mem hmul) := by
  refine ⟨fun d e => ?_⟩
  have ht : d.transition = e.transition := by
    funext w m n hnm
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [d.transition_mk, e.transition_mk]
  have hp : d.product = e.product := by
    funext u v n
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [d.product_mk, e.product_mk]
  have hs : d.scalar = e.scalar := by
    funext n
    refine LinearMap.ext fun a => ?_
    rw [d.scalar_mk, e.scalar_mk]
  cases d
  cases e
  cases ht
  cases hp
  cases hs
  rfl

end HodgeAtoms.QuotientComponentProductData
