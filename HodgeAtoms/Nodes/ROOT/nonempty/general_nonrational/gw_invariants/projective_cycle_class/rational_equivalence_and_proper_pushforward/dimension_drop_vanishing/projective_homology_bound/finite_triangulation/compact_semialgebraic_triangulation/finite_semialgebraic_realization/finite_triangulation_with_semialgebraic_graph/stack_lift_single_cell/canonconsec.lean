module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.Analysis.Convex.Function.Basic

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftCanonConsec {n N0 : ℕ} {C0 : ℝ}
    {𝒟 : Set (Set (Fin n → ℝ))} {k : Set (Fin n → ℝ) → ℕ}
    {θ : ∀ D : Set (Fin n → ℝ), Fin (k D) → D → ℝ}
    {L0 K0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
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
    (hAextStrictAtVertex : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (v : EuclideanSpace ℝ (Fin N0)) (hvτ : v ∈ τ) (hv : v ∈ K0.space)
      (hvB : bpS ⟨v, hv⟩ ∈ cellOf τ hτ)
      (i j : Fin (k (cellOf τ hτ) + 2)), i.val < j.val → Aext τ hτ i v < Aext τ hτ j v) :
    ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (l : Fin (k (cellOf τ hτ) + 1)),
      TauCeti.IsConsecutiveSections Sfam τ
        (Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
        (Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩) := by
  intro τ hτ l
  obtain ⟨v0, hv0s, hv0space, hv0B⟩ := hcentVertex τ hτ
  have hv0hull : v0 ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr hv0s)
  refine ⟨fun x hx => hAextMono τ hτ _ _ (Nat.le_succ l.val) x
    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)), ⟨v0, hv0s, ?_⟩, ?_⟩
  · exact hAextStrictAtVertex τ hτ v0 hv0s hv0space hv0B _ _ (by show l.val < l.val + 1; omega)
  · intro c hc hle1 hle2
    rcases hSval τ hc with ⟨D, hD, hBDs, i, hcval⟩ | hc | hc
    · have hτhc : τ ∈ L0.faces := hS1 (τ, c) hc
      have hc0 : c v0 = θ (cellOf τ hτ) (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBDs i)
          ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
        (hcval v0 hv0s).trans (hFvalτ τ hτhc τ hτ (Finset.Subset.refl τ) D hD hBDs i
          ⟨v0, hv0space⟩ hv0hull hv0B)
      have hAmid : ∀ (q : Fin (k (cellOf τ hτ))),
          Aext τ hτ ⟨q.val + 1, by have h1 := q.isLt; omega⟩ v0 =
            θ (cellOf τ hτ) q ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ := by
        intro q
        rw [hAextSucc τ hτ q v0, haff τ hτ _ _ _ _ (Finset.mem_coe.mpr hv0s),
          hFvalτ τ hτ τ hτ (Finset.Subset.refl τ) (cellOf τ hτ) (hcellOf_spec τ hτ).1
            subset_closure q ⟨v0, hv0space⟩ hv0hull hv0B,
          hσself (cellOf τ hτ) (hcellOf_spec τ hτ).1 q ⟨bpS ⟨v0, hv0space⟩, hv0B⟩]
      have hidxeq : (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBDs i).val + 1 = l.val ∨
          (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBDs i).val + 1 = l.val + 1 := by
        by_contra hne
        push_neg at hne
        obtain ⟨hne1, hne2⟩ := hne
        set q := σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBDs i with hqdef
        have hAmidq : Aext τ hτ ⟨q.val + 1, by have h1 := q.isLt; omega⟩ v0 =
            θ (cellOf τ hτ) q ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ := hAmid q
        rcases lt_trichotomy (q.val + 1) l.val with hlt | heq | hgt
        · have hlt' := hAextStrictAtVertex τ hτ v0 hv0s hv0space hv0B
            ⟨q.val + 1, by have h1 := q.isLt; omega⟩ ⟨l.val, by have h1 := l.isLt; omega⟩ (by omega)
          rw [hAmidq] at hlt'
          have hle := hle1 v0 hv0s
          rw [hc0] at hle
          linarith [hlt', hle]
        · exact hne1 heq
        · rcases lt_trichotomy (l.val + 1) (q.val + 1) with hlt | heq | hgt
          · have hlt' := hAextStrictAtVertex τ hτ v0 hv0s hv0space hv0B
              ⟨l.val + 1, by have h1 := l.isLt; omega⟩
              ⟨q.val + 1, by have h1 := q.isLt; omega⟩ (by omega)
            rw [hAmidq] at hlt'
            have hle := hle2 v0 hv0s
            rw [hc0] at hle
            linarith [hlt', hle]
          · exact hne2 heq.symm
          · have h1 := q.isLt
            have h2 := l.isLt
            omega
      have hnorm : ∀ v ∈ τ, c v =
          aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
            (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBDs i) v := by
        intro v hv
        rw [hcval v hv, hFnorm τ hτhc D hD hBDs i (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)),
          haff τ hτ _ _ _ _ (Finset.mem_coe.mpr hv)]
      rcases hidxeq with hidxeq | hidxeq
      · refine Or.inl (fun v hv => ?_)
        have hl0 : l.val ≠ 0 := by omega
        have hltop : l.val ≠ k (cellOf τ hτ) + 1 := by
          have h1 := l.isLt
          omega
        have hFinEq : (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBDs i) =
            (⟨l.val - 1, by have h1 := l.isLt; omega⟩ : Fin (k (cellOf τ hτ))) :=
          Fin.eq_of_val_eq (by show (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBDs i).val = l.val - 1; omega)
        rw [hnorm v hv, hFinEq, hAextMid τ hτ _ hl0 hltop v]
      · refine Or.inr (fun v hv => ?_)
        have hltop : l.val + 1 ≠ k (cellOf τ hτ) + 1 := by
          have h1 := (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBDs i).isLt
          omega
        have hFinEq : (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBDs i) =
            (⟨l.val + 1 - 1, by have h1 := (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBDs i).isLt; omega⟩ : Fin (k (cellOf τ hτ))) :=
          Fin.eq_of_val_eq (by show (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBDs i).val = l.val + 1 - 1; omega)
        have hl10 : (⟨l.val + 1, by have h1 := l.isLt; omega⟩ :
            Fin (k (cellOf τ hτ) + 2)).val ≠ 0 := by
          show l.val + 1 ≠ 0
          omega
        rw [hnorm v hv, hFinEq, hAextMid τ hτ _ hl10 hltop v]
    · -- `c` is the constant `C0` section.
      refine Or.inr (fun v hv => ?_)
      have hltop : l.val + 1 = k (cellOf τ hτ) + 1 := by
        by_contra hne
        have hlt' := hAextStrictAtVertex τ hτ v0 hv0s hv0space hv0B
          ⟨l.val + 1, by have h1 := l.isLt; omega⟩ ⟨k (cellOf τ hτ) + 1, by omega⟩
          (by show l.val + 1 < k (cellOf τ hτ) + 1; have h1 := l.isLt; omega)
        rw [hAextTop τ hτ ⟨k (cellOf τ hτ) + 1, by omega⟩ rfl v0] at hlt'
        have hc0v : c v0 = C0 := by
          rw [hc]
          rfl
        have hle := hle2 v0 hv0s
        rw [hc0v] at hle
        linarith [hlt', hle]
      have htop : (⟨l.val + 1, by have h1 := l.isLt; omega⟩ :
          Fin (k (cellOf τ hτ) + 2)).val = k (cellOf τ hτ) + 1 := hltop
      rw [hc, hAextTop τ hτ _ htop v]
      rfl
    · -- `c` is the constant `-C0` section.
      refine Or.inl (fun v hv => ?_)
      have hl0 : l.val = 0 := by
        by_contra hne
        have hlt' := hAextStrictAtVertex τ hτ v0 hv0s hv0space hv0B
          ⟨0, by omega⟩ ⟨l.val, by have h1 := l.isLt; omega⟩ (by show 0 < l.val; omega)
        rw [hAext0 τ hτ ⟨0, by omega⟩ rfl v0] at hlt'
        have hc0v : c v0 = -C0 := by
          rw [hc]
          rfl
        have hle := hle1 v0 hv0s
        rw [hc0v] at hle
        linarith [hlt', hle]
      have hzero : (⟨l.val, by have h1 := l.isLt; omega⟩ :
          Fin (k (cellOf τ hτ) + 2)).val = 0 := hl0
      rw [hc, hAext0 τ hτ _ hzero v]
      rfl
-- The box over the base complex is covered by the rectilinear cells.

end HodgeAtoms
