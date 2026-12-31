module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.Analysis.Convex.Function.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftFmono {n N0 : ℕ} {C0 M : ℝ}
    {𝒟 : Set (Set (Fin n → ℝ))} {k : Set (Fin n → ℝ) → ℕ}
    {θ : ∀ D : Set (Fin n → ℝ), Fin (k D) → D → ℝ}
    {L0 K0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    {σfun : ∀ (C : Set (Fin n → ℝ)), C ∈ 𝒟 → ∀ (B : Set (Fin n → ℝ)), B ∈ 𝒟 →
      B ⊆ closure C → Fin (k C) → Fin (k B)}
    {cellOf : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))), τ ∈ L0.faces → Set (Fin n → ℝ)}
    {Ffun : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟), cellOf τ hτ ⊆ closure D → Fin (k D) →
        EuclideanSpace ℝ (Fin N0) → ℝ}
    {Fext : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
        Fin (k (cellOf τ hτ) + 2) → EuclideanSpace ℝ (Fin N0) → ℝ}
    {Aext : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
        Fin (k (cellOf τ hτ) + 2) → (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)}
    {aff : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟), cellOf τ hτ ⊆ closure D → Fin (k D) →
        (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)}
    {bpS : K0.space → (Fin n → ℝ)}
    (hstack : BoundaryMatchingSemialgebraicStacks 𝒟 k θ)
    (hL0space : L0.space = K0.space)
    (hcellOf_spec : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      cellOf τ hτ ∈ 𝒟 ∧ ∀ x : K0.space,
        x.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
          bpS x ∈ cellOf τ hτ)
    (hFcont : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
      ContinuousOn (Ffun t ht D hD hBD i) (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
    (hFint : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D))
        (x : K0.space),
        (hx : x.val ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))))) →
        Ffun t ht D hD hBD i x.val = θ (cellOf t ht)
          (σfun D hD (cellOf t ht) (hcellOf_spec t ht).1 hBD i)
          ⟨bpS x, (hcellOf_spec t ht).2 x hx⟩)
    (haff : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (⇑(aff t ht D hD hBD i)) (Ffun t ht D hD hBD i)
        (t : Set (EuclideanSpace ℝ (Fin N0))))
    (hLeInt : ∀ {f g : EuclideanSpace ℝ (Fin N0) → ℝ}
      (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (hf : ContinuousOn f (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (hg : ContinuousOn g (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (h : ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
        f x ≤ g x),
      ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))), f x ≤ g x)
    (hM : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D))
      (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) →
        |Ffun t ht D hD hBD i x| ≤ M)
    (hC0pos : 1 ≤ C0)
    (hC0gt : M < C0)
    (haffAbsHull : ∀ {f : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ}
      {s : Finset (EuclideanSpace ℝ (Fin N0))} (h : ∀ v ∈ s, |f v| ≤ M)
      {x : EuclideanSpace ℝ (Fin N0)},
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) → |f x| ≤ M)
    (haffStrictτ : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j1 j2 : Fin (k (cellOf τ hτ))), j1 < j2 →
      ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))),
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1 x <
          aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2 x)
    (hσself : ∀ (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟) (j : Fin (k B)) (x : B),
      σfun B hB B hB subset_closure j = j)
    (hFext0 : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = 0) (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ i x = -C0)
    (hFextTop : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)), Fext τ hτ i x = C0)
    (hFextMid : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val ≠ 0) (hi2 : i.val ≠ k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ i x = Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
        (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x)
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
        (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x) :
    ((∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j1 j2 : Fin (k (cellOf τ hτ))), j1 ≤ j2 →
      ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
        Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1 x ≤
          Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2 x) ∧
      (∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (x : EuclideanSpace ℝ (Fin N0))
      (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
      (i j : Fin (k (cellOf τ hτ) + 2)), i < j → Aext τ hτ i x < Aext τ hτ j x) ∧
      (∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (y : K0.space)
      (hy : y.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
      (i j : Fin (k (cellOf τ hτ) + 2)), i < j → Fext τ hτ i y.val < Fext τ hτ j y.val)) := by
  have hFmonoτ : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j1 j2 : Fin (k (cellOf τ hτ))), j1 ≤ j2 →
      ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
        Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1 x ≤
          Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2 x := by
    intro τ hτ j1 j2 hj x hx
    refine hLeInt τ hτ (hFcont τ hτ _ _ _ j1) (hFcont τ hτ _ _ _ j2) ?_ x hx
    intro y hy
    have hyspace : y ∈ K0.space := by
      have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hy)
      rwa [hL0space] at hmem
    refine (hFint τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1
      ⟨y, hyspace⟩ hy).trans_le ?_
    refine (congrArg (fun j => θ (cellOf τ hτ) j
      ⟨bpS ⟨y, hyspace⟩, (hcellOf_spec τ hτ).2 ⟨y, hyspace⟩ hy⟩)
      (hσself (cellOf τ hτ) (hcellOf_spec τ hτ).1 j1
        ⟨bpS ⟨y, hyspace⟩, (hcellOf_spec τ hτ).2 ⟨y, hyspace⟩ hy⟩)).le.trans ?_
    refine (((hstack.stack (cellOf τ hτ) (hcellOf_spec τ hτ).1).strictMono
      ⟨bpS ⟨y, hyspace⟩, (hcellOf_spec τ hτ).2 ⟨y, hyspace⟩ hy⟩).monotone hj).trans ?_
    refine ((congrArg (fun j => θ (cellOf τ hτ) j
      ⟨bpS ⟨y, hyspace⟩, (hcellOf_spec τ hτ).2 ⟨y, hyspace⟩ hy⟩)
      (hσself (cellOf τ hτ) (hcellOf_spec τ hτ).1 j2
        ⟨bpS ⟨y, hyspace⟩, (hcellOf_spec τ hτ).2 ⟨y, hyspace⟩ hy⟩)).symm.le).trans ?_
    exact (hFint τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2
      ⟨y, hyspace⟩ hy).symm.le
  -- Extended canonical families are strictly monotone at interior points.
  have hAextStrict : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (x : EuclideanSpace ℝ (Fin N0))
      (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
      (i j : Fin (k (cellOf τ hτ) + 2)), i < j → Aext τ hτ i x < Aext τ hτ j x := by
    intro τ hτ x hx i j hij
    have hijv : i.val < j.val := hij
    have hbnd : ∀ l : Fin (k (cellOf τ hτ)),
        |aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure l x| ≤ M := by
      intro l
      refine haffAbsHull (fun v hv => ?_) (intrinsicInterior_subset hx)
      rw [haff τ hτ _ _ _ _ (Finset.mem_coe.mpr hv)]
      exact hM τ hτ _ _ _ l v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
    by_cases hi0 : i.val = 0
    · rw [hAext0 τ hτ i hi0 x]
      by_cases hjtop : j.val = k (cellOf τ hτ) + 1
      · rw [hAextTop τ hτ j hjtop x]
        linarith [hC0pos]
      · have hj0 : j.val ≠ 0 := by omega
        rw [hAextMid τ hτ j hj0 hjtop x]
        have hb := hbnd (⟨j.val - 1, by have h1 := j.isLt; omega⟩ : Fin (k (cellOf τ hτ)))
        linarith [(abs_le.mp hb).1, hC0gt]
    · by_cases hjtop : j.val = k (cellOf τ hτ) + 1
      · have hitop : i.val ≠ k (cellOf τ hτ) + 1 := by omega
        rw [hAextTop τ hτ j hjtop x, hAextMid τ hτ i hi0 hitop x]
        have hb := hbnd (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ)))
        linarith [(abs_le.mp hb).2, hC0gt]
      · have hitop : i.val ≠ k (cellOf τ hτ) + 1 := by omega
        have hj0 : j.val ≠ 0 := by omega
        rw [hAextMid τ hτ i hi0 hitop x, hAextMid τ hτ j hj0 hjtop x]
        have hjlt : (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) <
            (⟨j.val - 1, by have h1 := j.isLt; omega⟩ : Fin (k (cellOf τ hτ))) := by
          show i.val - 1 < j.val - 1
          omega
        exact haffStrictτ τ hτ _ _ hjlt x hx
  have hFextStrict : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (y : K0.space)
      (hy : y.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
      (i j : Fin (k (cellOf τ hτ) + 2)), i < j → Fext τ hτ i y.val < Fext τ hτ j y.val := by
    intro τ hτ y hy i j hij
    have hijv : i.val < j.val := hij
    by_cases hi0 : i.val = 0
    · rw [hFext0 τ hτ i hi0 y.val]
      by_cases hjtop : j.val = k (cellOf τ hτ) + 1
      · rw [hFextTop τ hτ j hjtop y.val]
        linarith [hC0pos]
      · have hj0 : j.val ≠ 0 := by omega
        rw [hFextMid τ hτ j hj0 hjtop y.val]
        have hb := abs_le.mp (hM τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure (⟨j.val - 1, by have h1 := j.isLt; omega⟩ : Fin (k (cellOf τ hτ))) y.val
          (intrinsicInterior_subset hy))
        linarith [hb.1, hC0gt]
    · by_cases hjtop : j.val = k (cellOf τ hτ) + 1
      · have hitop : i.val ≠ k (cellOf τ hτ) + 1 := by omega
        rw [hFextTop τ hτ j hjtop y.val, hFextMid τ hτ i hi0 hitop y.val]
        have hb := abs_le.mp (hM τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) y.val
          (intrinsicInterior_subset hy))
        linarith [hb.2, hC0gt]
      · have hitop : i.val ≠ k (cellOf τ hτ) + 1 := by omega
        have hj0 : j.val ≠ 0 := by omega
        rw [hFextMid τ hτ i hi0 hitop y.val, hFextMid τ hτ j hj0 hjtop y.val]
        refine (hFint τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) y hy).trans_lt ?_
        refine (congrArg (fun jj => θ (cellOf τ hτ) jj
          ⟨bpS y, (hcellOf_spec τ hτ).2 y hy⟩)
          (hσself (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ)))
            ⟨bpS y, (hcellOf_spec τ hτ).2 y hy⟩)).trans_lt ?_
        have hjlt : (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) <
            (⟨j.val - 1, by have h1 := j.isLt; omega⟩ : Fin (k (cellOf τ hτ))) := by
          show i.val - 1 < j.val - 1
          omega
        refine (((hstack.stack (cellOf τ hτ) (hcellOf_spec τ hτ).1).strictMono
          ⟨bpS y, (hcellOf_spec τ hτ).2 y hy⟩).lt_iff_lt.mpr hjlt).trans_le ?_
        refine ((congrArg (fun jj => θ (cellOf τ hτ) jj
          ⟨bpS y, (hcellOf_spec τ hτ).2 y hy⟩)
          (hσself (cellOf τ hτ) (hcellOf_spec τ hτ).1
            (⟨j.val - 1, by have h1 := j.isLt; omega⟩ : Fin (k (cellOf τ hτ)))
            ⟨bpS y, (hcellOf_spec τ hτ).2 y hy⟩)).symm.le).trans ?_
        exact (hFint τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          (⟨j.val - 1, by have h1 := j.isLt; omega⟩ : Fin (k (cellOf τ hτ))) y hy).symm.le
  -- Bracketing a value between consecutive extended values.
  exact ⟨hFmonoτ, hAextStrict, hFextStrict⟩

end HodgeAtoms
