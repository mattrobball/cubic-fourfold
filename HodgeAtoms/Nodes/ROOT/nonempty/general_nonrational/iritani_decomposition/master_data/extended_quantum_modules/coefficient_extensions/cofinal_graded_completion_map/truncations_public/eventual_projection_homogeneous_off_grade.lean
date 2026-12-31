module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations_public.EventualDegreewiseProjection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api

public section

open scoped DirectSum
open CategoryTheory

namespace HodgeAtoms

/-- An eventual degreewise projection whose terms all lie in one fixed grade has
vanishing off-grade components. -/
@[blueprint "eventual_projection_homogeneous_off_grade"]
theorem eventualProjectionHomogeneousOffGrade
    {R P A I T : Type} [CommRing R] [Ring P] [Algebra R P] [Ring A] [Ring T]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg : ∀ a : R, algebraMap R P a ∈ G 0}
    {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (q : QuotientComponentProductData G K J alg mul)
    (asCompletion : T → degreewiseBulkCoordinateCompletion q)
    (terms : A → I → P) (F : A →+* T)
    (h : EventualDegreewiseProjection q asCompletion terms F)
    (x : A) (w : ℤ) (hgrade : ∀ i, terms x i ∈ G w) :
    ∀ v : ℤ, v ≠ w →
      degreewiseCompletionComponent q (asCompletion (F x)) v = 0 := by
  intro v hv
  apply TauCeti.ModuleTower.lim_ext
  intro N
  obtain ⟨s, hs⟩ :=
    (eventualDegreewiseProjection_iff q asCompletion terms F).mp h x v N
  have hsum : (∑ i ∈ s, terms x i) ∈ G w := by
    refine Submodule.sum_mem _ ?_
    intro i _
    exact hgrade i
  let g : G w := ⟨∑ i ∈ s, terms x i, hsum⟩
  have hcanon :
      degreewiseCompletionCanonicalMap q (∑ i ∈ s, terms x i) =
        DirectSum.of (fun i => ↥((q.quotientTower i).lim)) w
          (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) g) :=
    degreewiseCompletionCanonicalMap_of_mem q w g
  have hcomp :
      degreewiseCompletionComponent q
          (degreewiseCompletionCanonicalMap q (∑ i ∈ s, terms x i)) v = 0 := by
    rw [degreewiseCompletionComponent_eq_apply, hcanon]
    exact DirectSum.of_eq_of_ne (β := fun i => ↥((q.quotientTower i).lim)) w v _ hv
  have hπ := hs s (Finset.Subset.refl _)
  rw [hπ, hcomp, map_zero]

end HodgeAtoms
