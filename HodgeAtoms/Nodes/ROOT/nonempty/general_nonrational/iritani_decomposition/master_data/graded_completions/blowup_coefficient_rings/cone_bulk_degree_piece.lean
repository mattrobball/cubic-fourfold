module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import TauCeti.Algebra.DirectSum.Internal

public section

open scoped TensorProduct DirectSum

universe u v

namespace HodgeAtoms

/-- The homogeneous elements of degree `w` of a degreewise graded completion
`⨁ u, lim_n P_u ⧸ K u n` (for example a cone-bulk completion `data.2.2.2.2.1.1`): the image of
the degree-`w` summand. -/
@[blueprint "cone_bulk_degree_piece"]
noncomputable def degreewiseCompletionDegreePiece
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ) :
    Submodule R (degreewiseBulkCoordinateCompletion q) :=
  LinearMap.range (DirectSum.lof R ℤ (fun u => (q.quotientTower u).lim) w)

/-- An element of a degreewise graded completion is homogeneous of degree `w` exactly when all
its components in degrees `u ≠ w` vanish. -/
theorem mem_degreewiseCompletionDegreePiece_iff
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ)
    (x : degreewiseBulkCoordinateCompletion q) :
    x ∈ (DirectSum.summand R (fun u => (q.quotientTower u).lim) w :
        Submodule R (degreewiseBulkCoordinateCompletion q)) ↔
      ∀ u, u ≠ w → degreewiseCompletionComponent q x u = 0 := by
  classical
  rw [DirectSum.summand_def]
  change x ∈ LinearMap.range (DirectSum.lof R ℤ (fun u => (q.quotientTower u).lim) w) ↔
    ∀ u, u ≠ w → (show ⨁ i : ℤ, ↥((q.quotientTower i).lim) from x) u = 0
  constructor
  · rintro ⟨y, rfl⟩ u hu
    rw [DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne _ _ _ hu
  · intro h
    refine ⟨(show ⨁ i : ℤ, ↥((q.quotientTower i).lim) from x) w, ?_⟩
    ext u : 1
    rw [DirectSum.lof_eq_of]
    by_cases hu : u = w
    · subst hu
      exact DirectSum.of_eq_same _ _
    · rw [h u hu]
      exact DirectSum.of_eq_of_ne _ _ _ hu


end HodgeAtoms
