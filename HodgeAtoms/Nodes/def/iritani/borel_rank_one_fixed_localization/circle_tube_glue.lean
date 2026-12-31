module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Separation.Hausdorff

public section

open Set Topology

namespace HodgeAtoms

set_option quotPrecheck false

/-- `Tube[K, N, S, O]`: an open `V` with `S ⊆ V ⊆ O`, invariant under `K`, and an equivariant
deformation retraction of `V` onto `S` which fixes `S`. -/
local notation "Tube[" K ", " N ", " S ", " O "]" =>
  ∃ (V : Set N) (h : unitInterval × N → N), IsOpen V ∧ V ⊆ O ∧ S ⊆ V ∧
    ContinuousOn h (univ ×ˢ V) ∧ (∀ t : K, ∀ y ∈ V, t • y ∈ V) ∧
    (∀ s, ∀ y ∈ V, h (s, y) ∈ V) ∧ (∀ y ∈ V, h (0, y) = y) ∧ (∀ y ∈ V, h (1, y) ∈ S) ∧
    (∀ s, ∀ y ∈ S, h (s, y) = y) ∧ ∀ t : K, ∀ s, ∀ y ∈ V, h (s, t • y) = t • h (s, y)

/-- Equivariant deformation retractions of neighborhoods lying in disjoint sets glue to one of
the union. -/
theorem equivariantNeighborhoodRetraction_iUnion {K N ι : Type*} [TopologicalSpace N] [SMul K N]
    (S O : ι → Set N) (hO : Pairwise fun i j => Disjoint (O i) (O j))
    (hT : ∀ i, Tube[K, N, S i, O i]) : Tube[K, N, ⋃ i, S i, ⋃ i, O i] := by
  classical
  choose V h hVo hVO hSV hc hVs hm h0 h1 hS hs using hT
  have huniq {i j : ι} {y : N} (hi : y ∈ V i) (hj : y ∈ V j) : i = j := by
    by_contra hij
    exact disjoint_left.1 (hO hij) (hVO i hi) (hVO j hj)
  let H (p : unitInterval × N) : N := if hp : ∃ i, p.2 ∈ V i then h hp.choose p else p.2
  have hH {i : ι} {y : N} (hy : y ∈ V i) (s : unitInterval) : H (s, y) = h i (s, y) := by
    have hp : ∃ i, y ∈ V i := ⟨i, hy⟩
    have he : hp.choose = i := huniq hp.choose_spec hy
    change (if hp : ∃ i, y ∈ V i then h hp.choose (s, y) else y) = _
    rw [dite_eq_left hp, he]
  refine ⟨⋃ i, V i, H, isOpen_iUnion hVo, iUnion_mono hVO, iUnion_mono hSV, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rintro ⟨s, y⟩ ⟨-, hy⟩
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    have hn : (univ : Set unitInterval) ×ˢ V i ∈ 𝓝 (s, y) :=
      (isOpen_univ.prod (hVo i)).mem_nhds ⟨mem_univ _, hy⟩
    refine (((hc i).continuousAt hn).congr ?_).continuousWithinAt
    filter_upwards [hn] with q hq
    exact (hH hq.2 q.1).symm
  · intro t y hy
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨i, hVs i t y hy⟩
  · intro s y hy
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    rw [hH hy]
    exact mem_iUnion.2 ⟨i, hm i s y hy⟩
  · intro y hy
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    rw [hH hy, h0 i y hy]
  · intro y hy
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    rw [hH hy]
    exact mem_iUnion.2 ⟨i, h1 i y hy⟩
  · intro s y hy
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    rw [hH (hSV i hy), hS i s y hy]
  · intro t s y hy
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    rw [hH hy, hH (hVs i t y hy), hs i t s y hy]

/-- An equivariant open embedding carries an equivariant deformation retraction of a neighborhood
to one of the image. -/
theorem equivariantNeighborhoodRetraction_image {K M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [SMul K M] [SMul K N] (j : M → N) (hj : IsOpenEmbedding j)
    (hjs : ∀ (t : K) (x : M), j (t • x) = t • j x) (S O : Set M)
    (hT : Tube[K, M, S, O]) : Tube[K, N, j '' S, j '' O] := by
  classical
  obtain ⟨V, h, hVo, hVO, hSV, hc, hVs, hm, h0, h1, hS, hs⟩ := hT
  let H (p : unitInterval × N) : N := if hp : ∃ x, j x = p.2 then j (h (p.1, hp.choose)) else p.2
  have hH (s : unitInterval) (x : M) : H (s, j x) = j (h (s, x)) := by
    have hp : ∃ x', j x' = j x := ⟨x, rfl⟩
    have he : hp.choose = x := hj.injective hp.choose_spec
    change (if hp : ∃ x', j x' = j x then j (h (s, hp.choose)) else j x) = _
    rw [dite_eq_left hp, he]
  refine ⟨j '' V, H, hj.isOpenMap V hVo, image_mono hVO, image_mono hSV, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
    have hn : (univ : Set unitInterval) ×ˢ V ∈ 𝓝 (s, x) :=
      (isOpen_univ.prod hVo).mem_nhds ⟨mem_univ _, hx⟩
    have he : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) j) :=
      IsOpenEmbedding.id.prodMap hj
    have h2 : ContinuousAt (H ∘ Prod.map id j) (s, x) := by
      have h3 : H ∘ Prod.map id j = j ∘ h := funext fun q => hH q.1 q.2
      rw [h3]
      exact hj.continuous.continuousAt.comp (hc.continuousAt hn)
    exact (he.continuousAt_iff.1 h2).continuousWithinAt
  · rintro t _ ⟨x, hx, rfl⟩
    exact ⟨t • x, hVs t x hx, hjs t x⟩
  · rintro s _ ⟨x, hx, rfl⟩
    rw [hH]
    exact mem_image_of_mem _ (hm s x hx)
  · rintro _ ⟨x, hx, rfl⟩
    rw [hH, h0 x hx]
  · rintro _ ⟨x, hx, rfl⟩
    rw [hH]
    exact mem_image_of_mem _ (h1 x hx)
  · rintro s _ ⟨x, hx, rfl⟩
    rw [hH, hS s x hx]
  · rintro t s _ ⟨x, hx, rfl⟩
    rw [← hjs, hH, hH, hs t s x hx, hjs]

/-- Finitely many disjoint compact sets of a Hausdorff space lie in pairwise disjoint open sets. -/
theorem exists_pairwise_disjoint_opens_of_isCompact {N ι : Type*} [TopologicalSpace N] [T2Space N]
    [Finite ι] (C : ι → Set N) (hC : ∀ i, IsCompact (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) :
    ∃ O : ι → Set N, (∀ i, IsOpen (O i)) ∧ (∀ i, C i ⊆ O i) ∧
      Pairwise fun i j => Disjoint (O i) (O j) := by
  have hsep (i j : ι) : ∃ A B : Set N, IsOpen A ∧ IsOpen B ∧ C i ⊆ A ∧ C j ⊆ B ∧
      (i ≠ j → Disjoint A B) := by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => absurd hij h⟩
    · obtain ⟨A, B, hA, hB, hCA, hCB, hAB⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hC i) (hC j) (hd hij)
      exact ⟨A, B, hA, hB, hCA, hCB, fun _ => hAB⟩
  choose A B hA hB hCA hCB hAB using hsep
  refine ⟨fun i => ⋂ j, A i j ∩ B j i, fun i => isOpen_iInter_of_finite fun j =>
    (hA i j).inter (hB j i), fun i => subset_iInter fun j => subset_inter (hCA i j) (hCB j i),
    fun i j hij => ?_⟩
  exact (hAB i j hij).mono ((iInter_subset _ j).trans inter_subset_left)
    ((iInter_subset _ i).trans inter_subset_right)

end HodgeAtoms
