module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
public import TauCeti.Analysis.Convex.RegionBetween
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.Analysis.Convex.Function.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftCollapseCanon {n N0 : ℕ} {C0 M : ℝ}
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
    (hL0space : L0.space = K0.space)
    (hstack : BoundaryMatchingSemialgebraicStacks 𝒟 k θ)
    (hcellOf_spec : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      cellOf τ hτ ∈ 𝒟 ∧ ∀ x : K0.space,
        x.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
          bpS x ∈ cellOf τ hτ)
    (haff : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (⇑(aff t ht D hD hBD i)) (Ffun t ht D hD hBD i)
        (t : Set (EuclideanSpace ℝ (Fin N0))))
    (hFcont : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
      ContinuousOn (Ffun t ht D hD hBD i) (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
    (hM : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D))
      (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) →
        |Ffun t ht D hD hBD i x| ≤ M)
    (hC0gt : M < C0)
    (hEqOnInt : ∀ {f g : EuclideanSpace ℝ (Fin N0) → ℝ}
      (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (hf : ContinuousOn f (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (hg : ContinuousOn g (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (h : ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
        f x = g x),
      Set.EqOn f g (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
    (haffAbsHull : ∀ {f : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ}
      {s : Finset (EuclideanSpace ℝ (Fin N0))} (h : ∀ v ∈ s, |f v| ≤ M)
      {x : EuclideanSpace ℝ (Fin N0)},
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) → |f x| ≤ M)
    (haffEqOn : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (hsub : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))))
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D)
      (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (⇑(aff t ht D hD hBD i)) (⇑(aff s hs D hD hBDs i))
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))))
    (haffNorm : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (⇑(aff s hs D hD hBDs i))
        (⇑(aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure
          (σfun D hD (cellOf s hs) (hcellOf_spec s hs).1 hBDs i)))
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))))
    (haffStrictτ : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (j1 j2 : Fin (k (cellOf τ hτ))), j1 < j2 →
      ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))),
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j1 x <
          aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j2 x)
    (hcarrier : ∀ {τ s : Finset (EuclideanSpace ℝ (Fin N0))} {x : EuclideanSpace ℝ (Fin N0)},
      τ ∈ L0.faces → s ∈ L0.faces →
      x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) → τ ⊆ s)
    (hcellMono : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (h : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0)))),
      cellOf s hs ⊆ closure (cellOf t ht))
    (hcellTrans : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (h : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))))
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D),
      cellOf s hs ⊆ closure D)
    (hσmonoPt : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (x : B) (i j : Fin (k C)), i ≤ j →
      σfun C hC B hB hsub i ≤ σfun C hC B hB hsub j)
    (hFvalτ : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ s)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D))
      (y : K0.space) (hyhull : y.val ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))
      (hyB : bpS y ∈ cellOf τ hτ),
      Ffun s hs D hD hBDs i y.val = θ (cellOf τ hτ)
        (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) ⟨bpS y, hyB⟩)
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
    ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (l : Fin (k (cellOf τ hτ) + 1)) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) →
      (Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ x =
        Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ x ↔
      Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ x =
        Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ x) := by
  intro τ hτ l x hx
  have hxspace : x ∈ K0.space := by
    have hmem := L0.convexHull_subset_space hτ hx
    rwa [hL0space] at hmem
  have hbndA : ∀ j : Fin (k (cellOf τ hτ)),
      |aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j x| ≤ M := by
    intro j
    refine haffAbsHull (fun v hv => ?_) hx
    rw [haff τ hτ _ _ _ _ (Finset.mem_coe.mpr hv)]
    exact hM τ hτ _ _ _ j v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
  have hbndF : ∀ j : Fin (k (cellOf τ hτ)),
      |Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j x| ≤ M :=
    fun j => abs_le.mpr ⟨(abs_le.mp (hM τ hτ _ _ _ j x hx)).1,
      (abs_le.mp (hM τ hτ _ _ _ j x hx)).2⟩
  by_cases hl0 : l.val = 0
  · by_cases hk0 : k (cellOf τ hτ) = 0
    · rw [hAext0 τ hτ _ (by show l.val = 0; exact hl0),
        hAextTop τ hτ _ (by show l.val + 1 = k (cellOf τ hτ) + 1; omega),
        hFext0 τ hτ _ (by show l.val = 0; exact hl0),
        hFextTop τ hτ _ (by show l.val + 1 = k (cellOf τ hτ) + 1; omega)]
    · have hkpos : 0 < k (cellOf τ hτ) := by omega
      have h1ne : (⟨l.val + 1, by have h1 := l.isLt; omega⟩ :
          Fin (k (cellOf τ hτ) + 2)).val ≠ k (cellOf τ hτ) + 1 := by
        show l.val + 1 ≠ k (cellOf τ hτ) + 1
        omega
      have h1ne0 : (⟨l.val + 1, by have h1 := l.isLt; omega⟩ :
          Fin (k (cellOf τ hτ) + 2)).val ≠ 0 := by
        show l.val + 1 ≠ 0
        omega
      rw [hAext0 τ hτ _ (by show l.val = 0; exact hl0), hAextMid τ hτ _ h1ne0 h1ne x,
        hFext0 τ hτ _ (by show l.val = 0; exact hl0), hFextMid τ hτ _ h1ne0 h1ne x]
      show (-C0 = aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          ⟨l.val, by have h1 := l.isLt; omega⟩ x ↔
        -C0 = Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          ⟨l.val, by have h1 := l.isLt; omega⟩ x)
      have hb := hbndA ⟨l.val, by have h1 := l.isLt; omega⟩
      have hb2 := hbndF ⟨l.val, by have h1 := l.isLt; omega⟩
      constructor
      · intro h
        exfalso
        have hle : -M ≤ -C0 := (abs_le.mp hb).1.trans h.symm.le
        linarith [hC0gt]
      · intro h
        exfalso
        have hle : -M ≤ -C0 := (abs_le.mp hb2).1.trans h.symm.le
        linarith [hC0gt]
  · by_cases hlk : l.val = k (cellOf τ hτ)
    · have hkpos : 0 < k (cellOf τ hτ) := by omega
      have h0ne : (⟨l.val, by have h1 := l.isLt; omega⟩ :
          Fin (k (cellOf τ hτ) + 2)).val ≠ 0 := by
        show l.val ≠ 0
        omega
      have htopne : (⟨l.val, by have h1 := l.isLt; omega⟩ :
          Fin (k (cellOf τ hτ) + 2)).val ≠ k (cellOf τ hτ) + 1 := by
        show l.val ≠ k (cellOf τ hτ) + 1
        omega
      rw [hAextMid τ hτ _ h0ne htopne x,
        hAextTop τ hτ _ (by show l.val + 1 = k (cellOf τ hτ) + 1; omega) x,
        hFextMid τ hτ _ h0ne htopne x,
        hFextTop τ hτ _ (by show l.val + 1 = k (cellOf τ hτ) + 1; omega) x]
      show (aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          ⟨l.val - 1, by have h1 := l.isLt; omega⟩ x = C0 ↔
        Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
          ⟨l.val - 1, by have h1 := l.isLt; omega⟩ x = C0)
      have hb := hbndA ⟨l.val - 1, by have h1 := l.isLt; omega⟩
      have hb2 := hbndF ⟨l.val - 1, by have h1 := l.isLt; omega⟩
      constructor
      · intro h
        exfalso
        have hle : C0 ≤ M := h.ge.trans (abs_le.mp hb).2
        linarith [hC0gt]
      · intro h
        exfalso
        have hle : C0 ≤ M := h.ge.trans (abs_le.mp hb2).2
        linarith [hC0gt]
    · have hmid0 : (⟨l.val, by have h1 := l.isLt; omega⟩ :
          Fin (k (cellOf τ hτ) + 2)).val ≠ 0 := by
        show l.val ≠ 0
        omega
      have hmidtop : (⟨l.val, by have h1 := l.isLt; omega⟩ :
          Fin (k (cellOf τ hτ) + 2)).val ≠ k (cellOf τ hτ) + 1 := by
        show l.val ≠ k (cellOf τ hτ) + 1
        omega
      have hmid0' : (⟨l.val + 1, by have h1 := l.isLt; omega⟩ :
          Fin (k (cellOf τ hτ) + 2)).val ≠ 0 := by
        show l.val + 1 ≠ 0
        omega
      have hmidtop' : (⟨l.val + 1, by have h1 := l.isLt; omega⟩ :
          Fin (k (cellOf τ hτ) + 2)).val ≠ k (cellOf τ hτ) + 1 := by
        show l.val + 1 ≠ k (cellOf τ hτ) + 1
        omega
      rw [hAextMid τ hτ _ hmid0 hmidtop x, hAextMid τ hτ _ hmid0' hmidtop' x,
        hFextMid τ hτ _ hmid0 hmidtop x, hFextMid τ hτ _ hmid0' hmidtop' x]
      obtain ⟨τ', hτ'hx, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior
        (L0.convexHull_subset_space hτ hx)
      obtain ⟨hτ', hxτ'⟩ := hτ'hx
      have hτ'τ : τ' ⊆ τ := hcarrier hτ' hτ hxτ' hx
      have hxτ'hull : x ∈ convexHull ℝ (τ' : Set (EuclideanSpace ℝ (Fin N0))) :=
        intrinsicInterior_subset hxτ'
      have hσeq_of_aff : aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
            ⟨l.val - 1, by have h1 := l.isLt; omega⟩ x =
          aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
            ⟨l.val, by have h1 := l.isLt; omega⟩ x →
          σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf τ' hτ') (hcellOf_spec τ' hτ').1
              (hcellMono τ hτ τ' hτ' hτ'τ)
              ⟨l.val - 1, by have h1 := l.isLt; omega⟩ =
            σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf τ' hτ') (hcellOf_spec τ' hτ').1
              (hcellMono τ hτ τ' hτ' hτ'τ)
              ⟨l.val, by have h1 := l.isLt; omega⟩ := by
        intro hae
        by_contra hne
        have hle : σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf τ' hτ')
              (hcellOf_spec τ' hτ').1 (hcellMono τ hτ τ' hτ' hτ'τ)
              ⟨l.val - 1, by have h1 := l.isLt; omega⟩ ≤
            σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf τ' hτ') (hcellOf_spec τ' hτ').1
              (hcellMono τ hτ τ' hτ' hτ'τ)
              ⟨l.val, by have h1 := l.isLt; omega⟩ :=
          hσmonoPt _ _ _ _ _ ⟨bpS ⟨x, hxspace⟩, (hcellOf_spec τ' hτ').2 ⟨x, hxspace⟩ hxτ'⟩
            _ _ (by
              show l.val - 1 ≤ l.val
              omega)
        have hlt : σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf τ' hτ')
              (hcellOf_spec τ' hτ').1 (hcellMono τ hτ τ' hτ' hτ'τ)
              ⟨l.val - 1, by have h1 := l.isLt; omega⟩ <
            σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf τ' hτ') (hcellOf_spec τ' hτ').1
              (hcellMono τ hτ τ' hτ' hτ'τ)
              ⟨l.val, by have h1 := l.isLt; omega⟩ :=
          lt_of_le_of_ne hle hne
        have e1 : aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
              ⟨l.val - 1, by have h1 := l.isLt; omega⟩ x =
            aff τ' hτ' (cellOf τ' hτ') (hcellOf_spec τ' hτ').1 subset_closure
              (σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf τ' hτ') (hcellOf_spec τ' hτ').1
                (hcellMono τ hτ τ' hτ' hτ'τ)
                ⟨l.val - 1, by have h1 := l.isLt; omega⟩) x :=
          (haffEqOn τ' hτ' τ hτ (Finset.coe_subset.mpr hτ'τ) (cellOf τ hτ)
            (hcellOf_spec τ hτ).1 subset_closure
            (hcellTrans τ hτ τ' hτ' (Finset.coe_subset.mpr hτ'τ) (cellOf τ hτ)
              (hcellOf_spec τ hτ).1 subset_closure)
            ⟨l.val - 1, by have h1 := l.isLt; omega⟩ hxτ'hull).trans
            (haffNorm τ' hτ' (cellOf τ hτ) (hcellOf_spec τ hτ).1
              (hcellTrans τ hτ τ' hτ' (Finset.coe_subset.mpr hτ'τ) (cellOf τ hτ)
                (hcellOf_spec τ hτ).1 subset_closure)
              ⟨l.val - 1, by have h1 := l.isLt; omega⟩ hxτ'hull)
        have e2 : aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
              ⟨l.val, by have h1 := l.isLt; omega⟩ x =
            aff τ' hτ' (cellOf τ' hτ') (hcellOf_spec τ' hτ').1 subset_closure
              (σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf τ' hτ') (hcellOf_spec τ' hτ').1
                (hcellMono τ hτ τ' hτ' hτ'τ)
                ⟨l.val, by have h1 := l.isLt; omega⟩) x :=
          (haffEqOn τ' hτ' τ hτ (Finset.coe_subset.mpr hτ'τ) (cellOf τ hτ)
            (hcellOf_spec τ hτ).1 subset_closure
            (hcellTrans τ hτ τ' hτ' (Finset.coe_subset.mpr hτ'τ) (cellOf τ hτ)
              (hcellOf_spec τ hτ).1 subset_closure)
            ⟨l.val, by have h1 := l.isLt; omega⟩ hxτ'hull).trans
            (haffNorm τ' hτ' (cellOf τ hτ) (hcellOf_spec τ hτ).1
              (hcellTrans τ hτ τ' hτ' (Finset.coe_subset.mpr hτ'τ) (cellOf τ hτ)
                (hcellOf_spec τ hτ).1 subset_closure)
              ⟨l.val, by have h1 := l.isLt; omega⟩ hxτ'hull)
        have hlt2 := haffStrictτ τ' hτ' _ _ hlt x hxτ'
        rw [e1, e2] at hae
        linarith [hae, hlt2]
      constructor
      · intro hae
        have hσeq := hσeq_of_aff hae
        exact (hFvalτ τ hτ τ' hτ' hτ'τ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
            ⟨l.val - 1, by have h1 := l.isLt; omega⟩ ⟨x, hxspace⟩ (intrinsicInterior_subset hxτ')
            ((hcellOf_spec τ' hτ').2 ⟨x, hxspace⟩ hxτ')).trans
          ((congrArg (fun j => θ (cellOf τ' hτ') j
              ⟨bpS ⟨x, hxspace⟩, (hcellOf_spec τ' hτ').2 ⟨x, hxspace⟩ hxτ'⟩) hσeq).trans
            (hFvalτ τ hτ τ' hτ' hτ'τ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
              ⟨l.val, by have h1 := l.isLt; omega⟩ ⟨x, hxspace⟩
              (intrinsicInterior_subset hxτ')
              ((hcellOf_spec τ' hτ').2 ⟨x, hxspace⟩ hxτ')).symm)
      · intro hFE
        have hσeq : σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf τ' hτ')
              (hcellOf_spec τ' hτ').1 (hcellMono τ hτ τ' hτ' hτ'τ)
              ⟨l.val - 1, by have h1 := l.isLt; omega⟩ =
            σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf τ' hτ') (hcellOf_spec τ' hτ').1
              (hcellMono τ hτ τ' hτ' hτ'τ)
              ⟨l.val, by have h1 := l.isLt; omega⟩ := by
          have e1 := hFvalτ τ hτ τ' hτ' hτ'τ (cellOf τ hτ) (hcellOf_spec τ hτ).1
            subset_closure ⟨l.val - 1, by have h1 := l.isLt; omega⟩ ⟨x, hxspace⟩
            (intrinsicInterior_subset hxτ') ((hcellOf_spec τ' hτ').2 ⟨x, hxspace⟩ hxτ')
          have e2 := hFvalτ τ hτ τ' hτ' hτ'τ (cellOf τ hτ) (hcellOf_spec τ hτ).1
            subset_closure ⟨l.val, by have h1 := l.isLt; omega⟩ ⟨x, hxspace⟩
            (intrinsicInterior_subset hxτ') ((hcellOf_spec τ' hτ').2 ⟨x, hxspace⟩ hxτ')
          have hFE2 : θ (cellOf τ' hτ')
              (σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf τ' hτ') (hcellOf_spec τ' hτ').1
                (hcellMono τ hτ τ' hτ' hτ'τ)
                ⟨l.val - 1, by have h1 := l.isLt; omega⟩)
              ⟨bpS ⟨x, hxspace⟩, (hcellOf_spec τ' hτ').2 ⟨x, hxspace⟩ hxτ'⟩ =
            θ (cellOf τ' hτ')
              (σfun (cellOf τ hτ) (hcellOf_spec τ hτ).1 (cellOf τ' hτ') (hcellOf_spec τ' hτ').1
                (hcellMono τ hτ τ' hτ' hτ'τ)
                ⟨l.val, by have h1 := l.isLt; omega⟩)
              ⟨bpS ⟨x, hxspace⟩, (hcellOf_spec τ' hτ').2 ⟨x, hxspace⟩ hxτ'⟩ :=
            e1.symm.trans (hFE.trans e2)
          exact ((hstack.stack (cellOf τ' hτ') (hcellOf_spec τ' hτ').1).strictMono
            ⟨bpS ⟨x, hxspace⟩, (hcellOf_spec τ' hτ').2 ⟨x, hxspace⟩ hxτ'⟩).injective hFE2
        have hEqInt : ∀ y ∈ intrinsicInterior ℝ
            (convexHull ℝ (τ' : Set (EuclideanSpace ℝ (Fin N0)))),
            Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
                ⟨l.val - 1, by have h1 := l.isLt; omega⟩ y =
              Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
                ⟨l.val, by have h1 := l.isLt; omega⟩ y := by
          intro y hy
          have hyspace : y ∈ K0.space := by
            have hmem := L0.convexHull_subset_space hτ' (intrinsicInterior_subset hy)
            rwa [hL0space] at hmem
          exact (hFvalτ τ hτ τ' hτ' hτ'τ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
              ⟨l.val - 1, by have h1 := l.isLt; omega⟩ ⟨y, hyspace⟩
              (intrinsicInterior_subset hy)
              ((hcellOf_spec τ' hτ').2 ⟨y, hyspace⟩ hy)).trans
            ((congrArg (fun j => θ (cellOf τ' hτ') j
                ⟨bpS ⟨y, hyspace⟩, (hcellOf_spec τ' hτ').2 ⟨y, hyspace⟩ hy⟩) hσeq).trans
              (hFvalτ τ hτ τ' hτ' hτ'τ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
                ⟨l.val, by have h1 := l.isLt; omega⟩ ⟨y, hyspace⟩
                (intrinsicInterior_subset hy)
                ((hcellOf_spec τ' hτ').2 ⟨y, hyspace⟩ hy)).symm)
        have hEqHull : Set.EqOn (Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
              ⟨l.val - 1, by have h1 := l.isLt; omega⟩)
            (Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
              ⟨l.val, by have h1 := l.isLt; omega⟩)
            (convexHull ℝ (τ' : Set (EuclideanSpace ℝ (Fin N0)))) :=
          hEqOnInt τ' hτ'
            ((hFcont τ hτ _ _ _ _).mono (convexHull_mono (Finset.coe_subset.mpr hτ'τ)))
            ((hFcont τ hτ _ _ _ _).mono (convexHull_mono (Finset.coe_subset.mpr hτ'τ)))
            hEqInt
        have hEqτ' : Set.EqOn (⇑(aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
              ⟨l.val - 1, by have h1 := l.isLt; omega⟩))
            (⇑(aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
              ⟨l.val, by have h1 := l.isLt; omega⟩)) (τ' : Set (EuclideanSpace ℝ (Fin N0))) := by
          intro v hv
          have hv' : v ∈ τ' := Finset.mem_coe.mp hv
          exact (haff τ hτ _ _ _ _ (Finset.mem_coe.mpr (hτ'τ hv'))).trans
            ((hEqHull (subset_convexHull ℝ _ hv')).trans
              (haff τ hτ _ _ _ _ (Finset.mem_coe.mpr (hτ'τ hv'))).symm)
        have hEqτ'' : Set.EqOn
            (aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
              ⟨l.val - 1, by have h1 := l.isLt; omega⟩).toAffineMap
            (aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
              ⟨l.val, by have h1 := l.isLt; omega⟩).toAffineMap
            (τ' : Set (EuclideanSpace ℝ (Fin N0))) := hEqτ'
        exact AffineMap.eqOn_affineSpan hEqτ''
          (convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex hxτ'hull)
-- Numerical piecewise-linear uniqueness on overlapping consecutive intervals.

end HodgeAtoms
