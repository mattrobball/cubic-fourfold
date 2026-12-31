module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.component_smooth_opens

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms
/-- In a closed cover by prestable curves with pairwise finite intersections, the
components of the total curve are the components of the pieces, without repetition. -/
theorem bigJFixed_clutch_components {K : Type} [Field K] {I : Type}
    (X : I → Scheme.{0}) (π : ∀ i, X i ⟶ Spec (.of K)) [∀ i, PrestableFamily (π i)]
    {Q : Scheme.{0}} (j : ∀ i, X i ⟶ Q) [∀ i, IsClosedImmersion (j i)]
    (cover : ∀ z : Q, ∃ i, z ∈ Set.range (j i))
    (cross : ∀ i l, i ≠ l → (Set.range (j i) ∩ Set.range (j l)).Finite) :
    (∀ i (E : Set (X i)), E ∈ irreducibleComponents (X i) →
      j i '' E ∈ irreducibleComponents Q) ∧
    (∀ D ∈ irreducibleComponents Q, ∃ i, ∃ E ∈ irreducibleComponents (X i), j i '' E = D) ∧
    (∀ i l (E : Set (X i)), E ∈ irreducibleComponents (X i) →
      j i '' E ⊆ Set.range (j l) → i = l) := by
  have one (i l : I) (E : Set (X i)) (hE : E ∈ irreducibleComponents (X i))
      (h : j i '' E ⊆ Set.range (j l)) : i = l := by
    by_contra hne
    obtain ⟨U, _, hu, _, sub, _⟩ :=
      Stack.exists_infinite_open_subset_irreducibleComponent (π i) hE isClosed_empty Set.finite_empty
    exact (hu.image (j i).isClosedEmbedding.injective.injOn)
      ((cross i l hne).subset (Set.subset_inter (Set.image_subset_range _ _)
        ((Set.image_mono sub).trans h)))
  have onto (D : Set Q) (hD : D ∈ irreducibleComponents Q) :
      ∃ i, ∃ E ∈ irreducibleComponents (X i), j i '' E = D := by
    obtain ⟨i, x, hx⟩ := cover hD.1.genericPoint
    have he := irreducibleComponent_mem_irreducibleComponents x
    refine ⟨i, _, he, ?_⟩
    have sub : D ⊆ j i '' irreducibleComponent x := by
      have eq := hD.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ hD)
      apply eq ▸ closure_minimal (Set.singleton_subset_iff.mpr
        (show hD.1.genericPoint ∈ j i '' irreducibleComponent x from
          ⟨x, mem_irreducibleComponent, hx⟩))
        ((j i).isClosedEmbedding.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ he))
    exact Set.Subset.antisymm (hD.2 (he.1.image _ (j i).continuous.continuousOn) sub) sub
  refine ⟨?_, onto, one⟩
  intro i E hE
  obtain ⟨D, hD, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (hE.1.image _ (j i).continuous.continuousOn)
  obtain ⟨l, F, hF, rfl⟩ := onto D hD
  have eq := one i l E hE (hsub.trans (Set.image_subset_range _ _))
  subst l
  have sub : E ⊆ F := fun x hx => by
    obtain ⟨y, hy, e⟩ := hsub ⟨x, hx, rfl⟩
    exact (j i).isClosedEmbedding.injective e ▸ hy
  rwa [Set.Subset.antisymm sub (hE.2 hF.1 sub)]

end HodgeAtoms
