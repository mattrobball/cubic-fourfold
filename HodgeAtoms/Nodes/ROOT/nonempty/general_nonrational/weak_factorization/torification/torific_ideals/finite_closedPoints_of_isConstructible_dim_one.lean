module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Constructible
public import StacksFrontier.Topology.Constructible.NoetherianNeighbourhood
public import StacksFrontier.Topology.Dimension.IrreducibleDimensionOne

public section

namespace HodgeAtoms

/-- A constructible subset of an irreducible Noetherian Jacobson space of topological Krull
dimension one, missing every value of an injective sequence of closed points, has only finitely
many closed points. -/
@[blueprint "finite_closedPoints_of_isConstructible_dim_one"]
theorem finite_closedPoints_of_isConstructible_dim_one {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] [TopologicalSpace.NoetherianSpace X] [JacobsonSpace X]
    (hdim : topologicalKrullDim X = 1) {S : Set X} (hS : Topology.IsConstructible S)
    {f : ℕ → X} (_hf : ∀ n, f n ∈ closedPoints X) (hfinj : Function.Injective f)
    (hmiss : ∀ n, f n ∉ S) :
    {x : X | x ∈ S ∧ x ∈ closedPoints X}.Finite := by
  have hproper : ∀ F : Set X, IsClosed F → F ≠ Set.univ → F.Finite := by
    intro F hF hne
    obtain ⟨T, hTfin, hTclosed, hTirr, hFunion⟩ :=
      TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hF
    have htfin : ∀ t ∈ T, t.Finite := by
      intro t ht
      rcases t.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · exact Set.finite_empty
      · have htne : t ≠ Set.univ := by
          intro htuniv
          apply hne
          apply Set.eq_univ_of_forall
          intro x
          rw [hFunion]
          exact Set.mem_sUnion.mpr ⟨t, ht, by rw [htuniv]; exact Set.mem_univ x⟩
        have hsing := Stacks.Topology.Dimension.properIrreducibleClosed_eq_singleton hdim
          ⟨t, hTirr t ht, hTclosed t ht⟩ htne hy
        have hteq : t = {y} := hsing
        rw [hteq]
        exact Set.finite_singleton _
    rw [hFunion]
    exact hTfin.sUnion htfin
  by_contra hinf
  have hdense : Dense S := by
    rw [dense_iff_closure_eq]
    by_contra hne
    have hfin := hproper _ isClosed_closure hne
    exact hinf (hfin.subset fun x hx => subset_closure hx.1)
  obtain ⟨V, hVopen, hVne, hVsub⟩ := (Stacks.Topology.IsConstructible.exists_isOpen_nonempty_subset_of_dense hS) hdense
  have hVcompl_fin : Vᶜ.Finite := by
    apply hproper _ hVopen.isClosed_compl
    intro h
    obtain ⟨x, hx⟩ := hVne
    have hxcompl : x ∈ Vᶜ := by rw [h]; exact Set.mem_univ x
    exact hxcompl hx
  have hrange_inf : (Set.range f).Infinite := Set.infinite_range_of_injective hfinj
  obtain ⟨n, hn⟩ : ∃ n, f n ∉ Vᶜ := by
    by_contra h
    push Not at h
    exact hrange_inf (hVcompl_fin.subset (Set.range_subset_iff.mpr h))
  have hmem : f n ∈ V := by
    rwa [Set.mem_compl_iff, not_not] at hn
  exact hmiss n (hVsub hmem)

end HodgeAtoms
