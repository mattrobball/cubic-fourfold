module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
public import TauCeti.Analysis.Convex.RegionBetween
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.Analysis.Convex.Function.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.canonconsec

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftBoxFin {n N0 : ℕ} {C0 : ℝ}
    {𝒟 : Set (Set (Fin n → ℝ))} {k : Set (Fin n → ℝ) → ℕ}
    {θ : ∀ D : Set (Fin n → ℝ), Fin (k D) → D → ℝ}
    {L0 K0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    {L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0) × ℝ)}
    {Sfam : Set (Finset (EuclideanSpace ℝ (Fin N0)) × (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ))}
    {σfun : ∀ (C : Set (Fin n → ℝ)), C ∈ 𝒟 → ∀ (B : Set (Fin n → ℝ)), B ∈ 𝒟 →
      B ⊆ closure C → Fin (k C) → Fin (k B)}
    {cellOf : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))), τ ∈ L0.faces → Set (Fin n → ℝ)}
    {Ffun : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟), cellOf τ hτ ⊆ closure D → Fin (k D) →
        EuclideanSpace ℝ (Fin N0) → ℝ}
    {Aext : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
        Fin (k (cellOf τ hτ) + 2) → (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)}
    {aff : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟), cellOf τ hτ ⊆ closure D → Fin (k D) →
        (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)}
    {bpS : K0.space → (Fin n → ℝ)}
    (hcellOf_spec : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      cellOf τ hτ ∈ 𝒟 ∧ ∀ x : K0.space,
        x.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
          bpS x ∈ cellOf τ hτ)
    (hcellTrans : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (h : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))))
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D),
      cellOf s hs ⊆ closure D)
    (hFval : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D))
      (x : K0.space) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure (cellOf t ht)) (hxB : bpS x ∈ B)
      (hxhull : x.val ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
      Ffun t ht D hD hBD i x.val = θ B
        (σfun (cellOf t ht) (hcellOf_spec t ht).1 B hB hsub
          (σfun D hD (cellOf t ht) (hcellOf_spec t ht).1 hBD i)) ⟨bpS x, hxB⟩)
    (haff : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (⇑(aff t ht D hD hBD i)) (Ffun t ht D hD hBD i)
        (t : Set (EuclideanSpace ℝ (Fin N0))))
    (hS1 : ∀ p ∈ Sfam, p.1 ∈ L0.faces)
    (hSval : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0)))
      {c : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ} (hc : (s, c) ∈ Sfam),
      (∃ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟)
        (hBDs : cellOf s (hS1 (s, c) hc) ⊆ closure D) (i : Fin (k D)),
        ∀ v ∈ s, c v = Ffun s (hS1 (s, c) hc) D hD hBDs i v) ∨
      c = ContinuousAffineMap.const ℝ _ C0 ∨ c = ContinuousAffineMap.const ℝ _ (-C0))
    (hcentVertex : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      ∃ v ∈ τ, ∃ hv : v ∈ K0.space, bpS ⟨v, hv⟩ ∈ cellOf τ hτ)
    (hFvalτ : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ s)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D))
      (y : K0.space) (hyhull : y.val ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))
      (hyB : bpS y ∈ cellOf τ hτ),
      Ffun s hs D hD hBDs i y.val = θ (cellOf τ hτ)
        (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) ⟨bpS y, hyB⟩)
    (hσself : ∀ (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟) (j : Fin (k B)) (x : B),
      σfun B hB B hB subset_closure j = j)
    (hFnorm : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (Ffun s hs D hD hBDs i)
        (Ffun s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure
          (σfun D hD (cellOf s hs) (hcellOf_spec s hs).1 hBDs i))
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))))
    (hAext0 : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = 0) (x : EuclideanSpace ℝ (Fin N0)),
      Aext τ hτ i x = -C0)
    (hAextTop : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)), Aext τ hτ i x = C0)
    (hAextMid : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val ≠ 0) (hi2 : i.val ≠ k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)),
      Aext τ hτ i x = aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
        (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x)
    (hAextSucc : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j : Fin (k (cellOf τ hτ))) (x : EuclideanSpace ℝ (Fin N0)),
      Aext τ hτ ⟨j.val + 1, by have h1 := j.isLt; omega⟩ x =
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j x)
    (hAextMono : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i j : Fin (k (cellOf τ hτ) + 2)), i.val ≤ j.val →
      ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
        Aext τ hτ i x ≤ Aext τ hτ j x)
    (hAextStrict : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (x : EuclideanSpace ℝ (Fin N0))
        (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
        (i j : Fin (k (cellOf τ hτ) + 2)), i < j → Aext τ hτ i x < Aext τ hτ j x)
    (hAextStrictAtVertex : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (v : EuclideanSpace ℝ (Fin N0)) (hvτ : v ∈ τ) (hv : v ∈ K0.space)
      (hvB : bpS ⟨v, hv⟩ ∈ cellOf τ hτ)
      (i j : Fin (k (cellOf τ hτ) + 2)), i.val < j.val → Aext τ hτ i v < Aext τ hτ j v)
    (hSfamdef : Sfam =
    {p | (p.1 ∈ L0.faces ∧ ∃ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
        (p.1 : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))) ∧
          p = (p.1, aff t ht D hD hBD i)) ∨
      (p.1 ∈ L0.faces ∧ (p.2 = ContinuousAffineMap.const ℝ _ C0 ∨
        p.2 = ContinuousAffineMap.const ℝ _ (-C0)))})
    (hbracket : ∀ (m : ℕ) (V : Fin (m + 2) → ℝ),
      (∀ i j : Fin (m + 2), i < j → V i < V j) →
      V ⟨0, by omega⟩ = -C0 → V ⟨m + 1, by omega⟩ = C0 →
      ∀ t ∈ Set.Icc (-C0) C0, ∃ l : Fin (m + 1),
        V ⟨l.val, by have h1 := l.isLt; omega⟩ ≤ t ∧
          t ≤ V ⟨l.val + 1, by have h1 := l.isLt; omega⟩)
    (hLspace : L.space = ⋃₀ TauCeti.rectilinearCells Sfam)
    (hSfine : Sfam.Finite)
    (hgraphfin : (TauCeti.rectilinearGraphs Sfam).Finite) :
    ((∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)), (τ, Aext τ hτ i) ∈ Sfam) ∧
      (∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (l : Fin (k (cellOf τ hτ) + 1)),
      TauCeti.IsConsecutiveSections Sfam τ
        (Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
        (Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)) ∧
      (∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 → p ∈ L.space) ∧
      ((TauCeti.rectilinearCells Sfam).Finite)) := by
  have hAextSfam : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)), (τ, Aext τ hτ i) ∈ Sfam := by
    intro τ hτ i
    by_cases hi0 : i.val = 0
    · have heq : Aext τ hτ i = ContinuousAffineMap.const ℝ _ (-C0) := by
        ext x
        rw [hAext0 τ hτ i hi0 x]
        rfl
      rw [hSfamdef]
      exact Or.inr ⟨hτ, Or.inr heq⟩
    by_cases hitop : i.val = k (cellOf τ hτ) + 1
    · have heq : Aext τ hτ i = ContinuousAffineMap.const ℝ _ C0 := by
        ext x
        rw [hAextTop τ hτ i hitop x]
        rfl
      rw [hSfamdef]
      exact Or.inr ⟨hτ, Or.inl heq⟩
    · have heq : Aext τ hτ i = aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) := by
        ext x
        exact hAextMid τ hτ i hi0 hitop x
      rw [hSfamdef]
      refine Or.inl ⟨hτ, τ, hτ, cellOf τ hτ, (hcellOf_spec τ hτ).1, subset_closure,
        ⟨i.val - 1, by have h1 := i.isLt; omega⟩, Finset.Subset.refl _, ?_⟩
      exact Prod.ext_iff.mpr ⟨rfl, heq⟩
  -- Consecutive canonical affine sections are consecutive in the family.
  have hCanonConsec := stackLiftCanonConsec hcellOf_spec hcellTrans hFval haff hS1 hSval
    hcentVertex hFvalτ hσself hFnorm hAext0 hAextTop hAextMid hAextSucc hAextMono hAextStrictAtVertex
  have hBoxSub : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 → p ∈ L.space := by
    intro p hp1 hp2
    rw [hLspace]
    obtain ⟨τ, hτhx, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hp1
    obtain ⟨hτ, hxτ⟩ := hτhx
    obtain ⟨l, hl1, hl2⟩ := hbracket (k (cellOf τ hτ)) (fun i => Aext τ hτ i p.1)
      (fun i j hij => hAextStrict τ hτ p.1 hxτ i j hij)
      (hAext0 τ hτ ⟨0, by omega⟩ rfl p.1)
      (hAextTop τ hτ ⟨k (cellOf τ hτ) + 1, by omega⟩ rfl p.1) p.2 hp2
    have hCmem : TauCeti.closedRegionBetween
        (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
        (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩))
        (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∈
        TauCeti.rectilinearCells Sfam :=
      TauCeti.mem_rectilinearCells.mpr (Or.inr (TauCeti.mem_rectilinearBands.mpr
        ⟨τ, Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩,
          Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩,
          hAextSfam τ hτ _, hAextSfam τ hτ _, hCanonConsec τ hτ l, rfl⟩))
    refine Set.mem_sUnion.mpr ⟨_, hCmem, ?_⟩
    exact TauCeti.mem_closedRegionBetween.mpr ⟨intrinsicInterior_subset hxτ, ⟨hl1, hl2⟩⟩
  -- There are only finitely many rectilinear cells.
  have hRectFin : (TauCeti.rectilinearCells Sfam).Finite := by
    have hbandfin : (TauCeti.rectilinearBands Sfam).Finite := by
      have hsub : TauCeti.rectilinearBands Sfam ⊆
          (fun q : (Finset (EuclideanSpace ℝ (Fin N0)) × (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)) ×
            (Finset (EuclideanSpace ℝ (Fin N0)) × (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)) =>
            TauCeti.closedRegionBetween (⇑q.1.2) (⇑q.2.2)
              (convexHull ℝ (q.1.1 : Set (EuclideanSpace ℝ (Fin N0))))) '' (Sfam ×ˢ Sfam) := by
        intro C hC
        obtain ⟨s, a, b, ha, hb, -, rfl⟩ := TauCeti.mem_rectilinearBands.mp hC
        exact ⟨((s, a), (s, b)), Set.mk_mem_prod ha hb, rfl⟩
      exact ((hSfine.prod hSfine).image _).subset hsub
    refine Set.Finite.subset (hgraphfin.union hbandfin) (fun C hC => ?_)
    exact TauCeti.mem_rectilinearCells.mp hC
  -- Reconstruction of a point of the transformed set from its box coordinates.
  exact ⟨hAextSfam, hCanonConsec, hBoxSub, hRectFin⟩

end HodgeAtoms
