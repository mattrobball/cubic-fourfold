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

theorem stackLiftCellData {n N0 : ℕ} {C0 M : ℝ}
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
    (hEqOnInt : ∀ {f g : EuclideanSpace ℝ (Fin N0) → ℝ}
      (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (hf : ContinuousOn f (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (hg : ContinuousOn g (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (h : ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
        f x = g x),
      Set.EqOn f g (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
    (hLeInt : ∀ {f g : EuclideanSpace ℝ (Fin N0) → ℝ}
      (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (hf : ContinuousOn f (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (hg : ContinuousOn g (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))))
      (h : ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
        f x ≤ g x),
      ∀ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))), f x ≤ g x)
    (hcellMono : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (h : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0)))),
      cellOf s hs ⊆ closure (cellOf t ht))
    (hcellTrans : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (h : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))))
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D),
      cellOf s hs ⊆ closure D)
    (haffEqOn : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (hsub : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))))
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D)
      (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (⇑(aff t ht D hD hBD i)) (⇑(aff s hs D hD hBDs i))
        (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))))
    (haffAbsHull : ∀ {f : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ}
      {s : Finset (EuclideanSpace ℝ (Fin N0))} (h : ∀ v ∈ s, |f v| ≤ M)
      {x : EuclideanSpace ℝ (Fin N0)},
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) → |f x| ≤ M)
    (haffleHull : ∀ {f g : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ}
      {s : Finset (EuclideanSpace ℝ (Fin N0))} (h : ∀ v ∈ s, f v ≤ g v)
      {x : EuclideanSpace ℝ (Fin N0)},
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) → f x ≤ g x)
    (hFvalτ : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ s)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D))
      (y : K0.space) (hyhull : y.val ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))
      (hyB : bpS y ∈ cellOf τ hτ),
      Ffun s hs D hD hBDs i y.val = θ (cellOf τ hτ)
        (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) ⟨bpS y, hyB⟩)
    (hcarrier : ∀ {τ s : Finset (EuclideanSpace ℝ (Fin N0))} {x : EuclideanSpace ℝ (Fin N0)},
      τ ∈ L0.faces → s ∈ L0.faces →
      x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) → τ ⊆ s)
    (hσmonoPt : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure C) (x : B) (i j : Fin (k C)), i ≤ j →
      σfun C hC B hB hsub i ≤ σfun C hC B hB hsub j)
    (hσself : ∀ (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟) (j : Fin (k B)) (x : B),
      σfun B hB B hB subset_closure j = j)
    (hσcoh : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (Bs : Set (Fin n → ℝ)) (hBs : Bs ∈ 𝒟)
      (hsubD : Bs ⊆ closure D) (Bτ : Set (Fin n → ℝ)) (hBτ : Bτ ∈ 𝒟)
      (hsubBs : Bτ ⊆ closure Bs) (hsubDτ : Bτ ⊆ closure D) (i : Fin (k D)) (x : Bτ),
      σfun D hD Bτ hBτ hsubDτ i = σfun Bs hBs Bτ hBτ hsubBs (σfun D hD Bs hBs hsubD i))
    (hcentVertex : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      ∃ v ∈ τ, ∃ hv : v ∈ K0.space, bpS ⟨v, hv⟩ ∈ cellOf τ hτ)
    (hM : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D))
      (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) →
        |Ffun t ht D hD hBD i x| ≤ M)
    (hC0nn : 0 ≤ C0)
    (hC0M : M ≤ C0)
    (hC0pos : 1 ≤ C0)
    (hC0gt : M < C0)
    (hSfamdef : Sfam =
    {p | (p.1 ∈ L0.faces ∧ ∃ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
        (p.1 : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))) ∧
          p = (p.1, aff t ht D hD hBD i)) ∨
      (p.1 ∈ L0.faces ∧ (p.2 = ContinuousAffineMap.const ℝ _ C0 ∨
        p.2 = ContinuousAffineMap.const ℝ _ (-C0)))})
    (hS1 : ∀ p ∈ Sfam, p.1 ∈ L0.faces) :
    ∀ C ∈ TauCeti.rectilinearCells Sfam,
      ∃ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
        (F1 F2 : EuclideanSpace ℝ (Fin N0) → ℝ) (a b : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ),
        C = TauCeti.closedRegionBetween (⇑a) (⇑b) (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        ContinuousOn F1 (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        ContinuousOn F2 (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        (∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))), F1 x ≤ F2 x) ∧
        (∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))), a x ≤ b x) ∧
        (∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))), a x = b x ↔ F1 x = F2 x) ∧
        ((∃ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D)),
          F1 = Ffun s hs D hD hBDs i ∧ a = aff s hs D hD hBDs i) ∨
          (F1 = (fun _ => C0) ∧ a = ContinuousAffineMap.const ℝ _ C0) ∨
          (F1 = (fun _ => -C0) ∧ a = ContinuousAffineMap.const ℝ _ (-C0))) ∧
        ((∃ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D)),
          F2 = Ffun s hs D hD hBDs i ∧ b = aff s hs D hD hBDs i) ∨
          (F2 = (fun _ => C0) ∧ b = ContinuousAffineMap.const ℝ _ C0) ∨
          (F2 = (fun _ => -C0) ∧ b = ContinuousAffineMap.const ℝ _ (-C0))) ∧
        ((∃ (D1 : Set (Fin n → ℝ)) (hD1 : D1 ∈ 𝒟) (hBD1s : cellOf s hs ⊆ closure D1) (i1 : Fin (k D1))
          (D2 : Set (Fin n → ℝ)) (hD2 : D2 ∈ 𝒟) (hBD2s : cellOf s hs ⊆ closure D2) (i2 : Fin (k D2)),
          F1 = Ffun s hs D1 hD1 hBD1s i1 ∧ F2 = Ffun s hs D2 hD2 hBD2s i2 ∧
          a = aff s hs D1 hD1 hBD1s i1 ∧ b = aff s hs D2 hD2 hBD2s i2 ∧
          (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBD2s i2).val ≤
            (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBD1s i1).val + 1) ∨
        (∃ (D2 : Set (Fin n → ℝ)) (hD2 : D2 ∈ 𝒟) (hBD2s : cellOf s hs ⊆ closure D2) (i2 : Fin (k D2)),
          F1 = (fun _ => -C0) ∧ F2 = Ffun s hs D2 hD2 hBD2s i2 ∧
          a = ContinuousAffineMap.const ℝ _ (-C0) ∧ b = aff s hs D2 hD2 hBD2s i2 ∧
          σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBD2s i2 =
            ⟨0, lt_of_le_of_lt (Nat.zero_le _)
              (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBD2s i2).isLt⟩) ∨
        (∃ (D1 : Set (Fin n → ℝ)) (hD1 : D1 ∈ 𝒟) (hBD1s : cellOf s hs ⊆ closure D1) (i1 : Fin (k D1)),
          F1 = Ffun s hs D1 hD1 hBD1s i1 ∧ F2 = (fun _ => C0) ∧
          a = aff s hs D1 hD1 hBD1s i1 ∧ b = ContinuousAffineMap.const ℝ _ C0 ∧
          (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBD1s i1).val + 1 =
            k (cellOf s hs)) ∨
        ((F1 = (fun _ => C0) ∧ F2 = (fun _ => C0)) ∨
          (F1 = (fun _ => -C0) ∧ F2 = (fun _ => -C0)) ∨
          (F1 = (fun _ => -C0) ∧ F2 = (fun _ => C0)))) := by
  intro C hC
  rcases TauCeti.mem_rectilinearCells.mp hC with hCgraph | hCband
  · obtain ⟨p, hpS, hCeq⟩ := TauCeti.mem_rectilinearGraphs.mp hCgraph
    have hs : p.1 ∈ L0.faces := hS1 p hpS
    rw [hSfamdef] at hpS
    rcases hpS with ⟨-, t, ht, D, hD, hBD, i, hsubt, hpeq⟩ | ⟨-, hconst⟩
    · have hBDs : cellOf p.1 hs ⊆ closure D := hcellTrans t ht p.1 hs hsubt D hD hBD
      have hp2 : p.2 = aff t ht D hD hBD i := congrArg Prod.snd hpeq
      refine ⟨p.1, hs, Ffun p.1 hs D hD hBDs i, Ffun p.1 hs D hD hBDs i,
        aff p.1 hs D hD hBDs i, aff p.1 hs D hD hBDs i, ?_,
        hFcont p.1 hs D hD hBDs i, hFcont p.1 hs D hD hBDs i,
        fun x _ => le_rfl, fun x _ => le_rfl, fun x _ => ⟨fun _ => rfl, fun _ => rfl⟩,
        Or.inl ⟨D, hD, hBDs, i, rfl, rfl⟩, Or.inl ⟨D, hD, hBDs, i, rfl, rfl⟩, Or.inl ⟨D, hD, hBDs, i, D, hD, hBDs, i, rfl, rfl, rfl, rfl, Nat.le_succ _⟩⟩
      have hEqOn : Set.EqOn (⇑p.2) (⇑(aff p.1 hs D hD hBDs i))
          (convexHull ℝ (p.1 : Set (EuclideanSpace ℝ (Fin N0)))) := by
        intro x hx
        rw [hp2]
        exact haffEqOn p.1 hs t ht hsubt D hD hBD hBDs i hx
      calc C = (convexHull ℝ (p.1 : Set (EuclideanSpace ℝ (Fin N0)))).graphOn (⇑p.2) := hCeq.symm
        _ = (convexHull ℝ (p.1 : Set (EuclideanSpace ℝ (Fin N0)))).graphOn
            (⇑(aff p.1 hs D hD hBDs i)) := Set.graphOn_inj.mpr hEqOn
        _ = TauCeti.closedRegionBetween (⇑(aff p.1 hs D hD hBDs i))
            (⇑(aff p.1 hs D hD hBDs i)) (convexHull ℝ (p.1 : Set (EuclideanSpace ℝ (Fin N0)))) :=
            (TauCeti.closedRegionBetween_self _ _).symm
    · rcases hconst with hconst | hconst
      · refine ⟨p.1, hs, fun _ => C0, fun _ => C0, p.2, p.2, ?_,
          continuousOn_const, continuousOn_const,
          fun x _ => le_rfl, fun x _ => le_rfl, fun x _ => ⟨fun _ => rfl, fun _ => rfl⟩,
          Or.inr (Or.inl ⟨rfl, hconst⟩), Or.inr (Or.inl ⟨rfl, hconst⟩), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        calc C = (convexHull ℝ (p.1 : Set (EuclideanSpace ℝ (Fin N0)))).graphOn (⇑p.2) := hCeq.symm
          _ = TauCeti.closedRegionBetween (⇑p.2) (⇑p.2)
              (convexHull ℝ (p.1 : Set (EuclideanSpace ℝ (Fin N0)))) :=
              (TauCeti.closedRegionBetween_self _ _).symm
      · refine ⟨p.1, hs, fun _ => -C0, fun _ => -C0, p.2, p.2, ?_,
          continuousOn_const, continuousOn_const,
          fun x _ => le_rfl, fun x _ => le_rfl, fun x _ => ⟨fun _ => rfl, fun _ => rfl⟩,
          Or.inr (Or.inr ⟨rfl, hconst⟩), Or.inr (Or.inr ⟨rfl, hconst⟩), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
        calc C = (convexHull ℝ (p.1 : Set (EuclideanSpace ℝ (Fin N0)))).graphOn (⇑p.2) := hCeq.symm
          _ = TauCeti.closedRegionBetween (⇑p.2) (⇑p.2)
              (convexHull ℝ (p.1 : Set (EuclideanSpace ℝ (Fin N0)))) :=
              (TauCeti.closedRegionBetween_self _ _).symm
  · obtain ⟨s, a0, b0, ha0S, hb0S, hconsec, hCeq⟩ := TauCeti.mem_rectilinearBands.mp hCband
    have hs : s ∈ L0.faces := hS1 (s, a0) ha0S
    rw [hSfamdef] at ha0S hb0S
    rcases ha0S with ⟨-, t1, ht1, D1, hD1, hBD1, i1, hsub1, hpeq1⟩ | ⟨-, hc1⟩ <;>
      rcases hb0S with ⟨-, t2, ht2, D2, hD2, hBD2, i2, hsub2, hpeq2⟩ | ⟨-, hc2⟩
    · -- Both sections are parents.
      have hBDs1 : cellOf s hs ⊆ closure D1 := hcellTrans t1 ht1 s hs hsub1 D1 hD1 hBD1
      have hBDs2 : cellOf s hs ⊆ closure D2 := hcellTrans t2 ht2 s hs hsub2 D2 hD2 hBD2
      have ha0eq : a0 = aff t1 ht1 D1 hD1 hBD1 i1 := congrArg Prod.snd hpeq1
      have hb0eq : b0 = aff t2 ht2 D2 hD2 hBD2 i2 := congrArg Prod.snd hpeq2
      have hEqOn_a : Set.EqOn (⇑a0) (⇑(aff s hs D1 hD1 hBDs1 i1))
          (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) := by
        intro x hx
        rw [ha0eq]
        exact haffEqOn s hs t1 ht1 hsub1 D1 hD1 hBD1 hBDs1 i1 hx
      have hEqOn_b : Set.EqOn (⇑b0) (⇑(aff s hs D2 hD2 hBDs2 i2))
          (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) := by
        intro x hx
        rw [hb0eq]
        exact haffEqOn s hs t2 ht2 hsub2 D2 hD2 hBD2 hBDs2 i2 hx
      have hFle : ∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))),
          Ffun s hs D1 hD1 hBDs1 i1 x ≤ Ffun s hs D2 hD2 hBDs2 i2 x := by
        obtain ⟨v0, hv0s, hv0space, hv0B⟩ := hcentVertex s hs
        have hle0 : Ffun s hs D1 hD1 hBDs1 i1 v0 ≤ Ffun s hs D2 hD2 hBDs2 i2 v0 := by
          have e1 : a0 v0 = Ffun s hs D1 hD1 hBDs1 i1 v0 :=
            (hEqOn_a (subset_convexHull ℝ _ hv0s)).trans
              (haff s hs D1 hD1 hBDs1 i1 (Finset.mem_coe.mpr hv0s))
          have e2 : b0 v0 = Ffun s hs D2 hD2 hBDs2 i2 v0 :=
            (hEqOn_b (subset_convexHull ℝ _ hv0s)).trans
              (haff s hs D2 hD2 hBDs2 i2 (Finset.mem_coe.mpr hv0s))
          rw [← e1, ← e2]
          exact hconsec.le v0 hv0s
        have hidxle : σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1 ≤
            σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2 := by
          have e1 := hFvalτ s hs s hs (Finset.Subset.refl s) D1 hD1 hBDs1 i1
            ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0s) hv0B
          have e2 := hFvalτ s hs s hs (Finset.Subset.refl s) D2 hD2 hBDs2 i2
            ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0s) hv0B
          exact ((hstack.stack (cellOf s hs) (hcellOf_spec s hs).1).strictMono
            ⟨bpS ⟨v0, hv0space⟩, hv0B⟩).le_iff_le.mp (by rw [← e1, ← e2]; exact hle0)
        intro x hx
        refine hLeInt s hs (hFcont s hs D1 hD1 hBDs1 i1) (hFcont s hs D2 hD2 hBDs2 i2)
          ?_ x hx
        intro y hy
        have hyspace : y ∈ K0.space := by
          have hmem := L0.convexHull_subset_space hs (intrinsicInterior_subset hy)
          rwa [hL0space] at hmem
        exact (hFint s hs D1 hD1 hBDs1 i1 ⟨y, hyspace⟩ hy).trans_le
          ((((hstack.stack (cellOf s hs) (hcellOf_spec s hs).1).strictMono
            ⟨bpS ⟨y, hyspace⟩, (hcellOf_spec s hs).2 ⟨y, hyspace⟩ hy⟩).monotone hidxle).trans
            (hFint s hs D2 hD2 hBDs2 i2 ⟨y, hyspace⟩ hy).symm.le)
      have hidxcond : (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2).val ≤
          (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1).val + 1 := by
        by_contra hgt
        push_neg at hgt
        set j0 : Fin (k (cellOf s hs)) :=
          ⟨(σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1).val + 1,
            lt_trans hgt (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2).isLt⟩
          with hj0def
        have hj0val : j0.val =
            (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1).val + 1 := by
          rw [hj0def]
        have hc0S : (s, aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0) ∈ Sfam := by
          rw [hSfamdef]
          exact Or.inl ⟨hs, s, hs, (cellOf s hs), (hcellOf_spec s hs).1, subset_closure, j0,
            Finset.Subset.refl _, rfl⟩
        have hle1 : ∀ v ∈ s, a0 v ≤
            aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v := by
          intro v hv
          have hvspace : v ∈ K0.space := by
            have hmem := L0.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
            rwa [hL0space] at hmem
          have hselv : ({v} : Finset (EuclideanSpace ℝ (Fin N0))) ∈ L0.faces :=
            (L0.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv)
              (Finset.singleton_nonempty v)
          have hvin : v ∈ intrinsicInterior ℝ
              (convexHull ℝ (({v} : Finset (EuclideanSpace ℝ (Fin N0))) :
                Set (EuclideanSpace ℝ (Fin N0)))) := by
            rw [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton]
            exact Set.mem_singleton v
          have hvB : bpS ⟨v, hvspace⟩ ∈ cellOf {v} hselv :=
            (hcellOf_spec {v} hselv).2 ⟨v, hvspace⟩ hvin
          refine (hEqOn_a (subset_convexHull ℝ _ hv)).trans_le ?_
          refine (haff s hs D1 hD1 hBDs1 i1 (Finset.mem_coe.mpr hv)).trans_le ?_
          refine (hFvalτ s hs {v} hselv (Finset.singleton_subset_iff.mpr hv) D1 hD1 hBDs1 i1
            ⟨v, hvspace⟩ (subset_convexHull ℝ _ (Finset.mem_singleton_self v)) hvB).trans_le ?_
          refine (congrArg (fun j => θ (cellOf {v} hselv) j ⟨bpS ⟨v, hvspace⟩, hvB⟩)
            (hσcoh D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 (cellOf {v} hselv)
              (hcellOf_spec {v} hselv).1
              (hcellMono s hs {v} hselv (Finset.singleton_subset_iff.mpr hv))
              (hcellTrans s hs {v} hselv (Finset.singleton_subset_iff.mpr hv) D1 hD1 hBDs1)
              i1 ⟨bpS ⟨v, hvspace⟩, hvB⟩)).le.trans ?_
          refine ((((hstack.stack (cellOf {v} hselv) (hcellOf_spec {v} hselv).1).strictMono
              ⟨bpS ⟨v, hvspace⟩, hvB⟩).monotone
            (hσmonoPt (cellOf s hs) (hcellOf_spec s hs).1 (cellOf {v} hselv)
              (hcellOf_spec {v} hselv).1
              (hcellMono s hs {v} hselv (Finset.singleton_subset_iff.mpr hv))
              ⟨bpS ⟨v, hvspace⟩, hvB⟩ _
              j0 (by
                show (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1).val ≤ j0.val
                omega))).trans ?_)
          exact ((hFvalτ s hs {v} hselv (Finset.singleton_subset_iff.mpr hv) (cellOf s hs)
              (hcellOf_spec s hs).1 subset_closure j0 ⟨v, hvspace⟩
              (subset_convexHull ℝ _ (Finset.mem_singleton_self v)) hvB).symm.le).trans
            (haff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0
              (Finset.mem_coe.mpr hv)).symm.le
        have hle2 : ∀ v ∈ s,
            aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v ≤ b0 v := by
          intro v hv
          have hvspace : v ∈ K0.space := by
            have hmem := L0.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
            rwa [hL0space] at hmem
          have hselv : ({v} : Finset (EuclideanSpace ℝ (Fin N0))) ∈ L0.faces :=
            (L0.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv)
              (Finset.singleton_nonempty v)
          have hvin : v ∈ intrinsicInterior ℝ
              (convexHull ℝ (({v} : Finset (EuclideanSpace ℝ (Fin N0))) :
                Set (EuclideanSpace ℝ (Fin N0)))) := by
            rw [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton]
            exact Set.mem_singleton v
          have hvB : bpS ⟨v, hvspace⟩ ∈ cellOf {v} hselv :=
            (hcellOf_spec {v} hselv).2 ⟨v, hvspace⟩ hvin
          refine (haff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0
            (Finset.mem_coe.mpr hv)).trans_le ?_
          refine (hFvalτ s hs {v} hselv (Finset.singleton_subset_iff.mpr hv) (cellOf s hs)
            (hcellOf_spec s hs).1 subset_closure j0 ⟨v, hvspace⟩
            (subset_convexHull ℝ _ (Finset.mem_singleton_self v)) hvB).trans_le ?_
          refine ((((hstack.stack (cellOf {v} hselv) (hcellOf_spec {v} hselv).1).strictMono
              ⟨bpS ⟨v, hvspace⟩, hvB⟩).monotone
            (hσmonoPt (cellOf s hs) (hcellOf_spec s hs).1 (cellOf {v} hselv)
              (hcellOf_spec {v} hselv).1
              (hcellMono s hs {v} hselv (Finset.singleton_subset_iff.mpr hv))
              ⟨bpS ⟨v, hvspace⟩, hvB⟩ j0
              (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2)
              (by
                show j0.val ≤ (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2).val
                omega))).trans ?_)
          refine (congrArg (fun j => θ (cellOf {v} hselv) j ⟨bpS ⟨v, hvspace⟩, hvB⟩)
            (hσcoh D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 (cellOf {v} hselv)
              (hcellOf_spec {v} hselv).1
              (hcellMono s hs {v} hselv (Finset.singleton_subset_iff.mpr hv))
              (hcellTrans s hs {v} hselv (Finset.singleton_subset_iff.mpr hv) D2 hD2 hBDs2)
              i2 ⟨bpS ⟨v, hvspace⟩, hvB⟩)).symm.le.trans ?_
          exact ((hFvalτ s hs {v} hselv (Finset.singleton_subset_iff.mpr hv) D2 hD2 hBDs2 i2
            ⟨v, hvspace⟩ (subset_convexHull ℝ _ (Finset.mem_singleton_self v)) hvB).symm.le).trans
            ((haff s hs D2 hD2 hBDs2 i2 (Finset.mem_coe.mpr hv)).symm.le.trans
              (hEqOn_b (subset_convexHull ℝ _ hv)).symm.le)
        rcases hconsec.eq_or_eq _ hc0S hle1 hle2 with hEq | hEq
        · obtain ⟨v0, hv0s, hv0space, hv0B⟩ := hcentVertex s hs
          have e1 : aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v0 =
              θ (cellOf s hs) j0 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
            (haff s hs _ _ _ _ (Finset.mem_coe.mpr hv0s)).trans
              ((hFvalτ s hs s hs (Finset.Subset.refl s) (cellOf s hs) (hcellOf_spec s hs).1
                  subset_closure j0 ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0s) hv0B).trans
                (congrArg (fun j => θ (cellOf s hs) j ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)
                  (hσself (cellOf s hs) (hcellOf_spec s hs).1 j0 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)))
          have e2 : a0 v0 =
              θ (cellOf s hs) (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1)
                ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
            (hEqOn_a (subset_convexHull ℝ _ hv0s)).trans
              ((haff s hs D1 hD1 hBDs1 i1 (Finset.mem_coe.mpr hv0s)).trans
                (hFvalτ s hs s hs (Finset.Subset.refl s) D1 hD1 hBDs1 i1
                  ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0s) hv0B))
          have hEq0 := hEq v0 hv0s
          rw [e1, e2] at hEq0
          have hidx : j0 = σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1 :=
            ((hstack.stack (cellOf s hs) (hcellOf_spec s hs).1).strictMono
              ⟨bpS ⟨v0, hv0space⟩, hv0B⟩).injective hEq0
          have hval : j0.val =
              (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1).val :=
            congrArg Fin.val hidx
          omega
        · obtain ⟨v0, hv0s, hv0space, hv0B⟩ := hcentVertex s hs
          have e1 : aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v0 =
              θ (cellOf s hs) j0 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
            (haff s hs _ _ _ _ (Finset.mem_coe.mpr hv0s)).trans
              ((hFvalτ s hs s hs (Finset.Subset.refl s) (cellOf s hs) (hcellOf_spec s hs).1
                  subset_closure j0 ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0s) hv0B).trans
                (congrArg (fun j => θ (cellOf s hs) j ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)
                  (hσself (cellOf s hs) (hcellOf_spec s hs).1 j0 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)))
          have e2 : b0 v0 =
              θ (cellOf s hs) (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2)
                ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
            (hEqOn_b (subset_convexHull ℝ _ hv0s)).trans
              ((haff s hs D2 hD2 hBDs2 i2 (Finset.mem_coe.mpr hv0s)).trans
                (hFvalτ s hs s hs (Finset.Subset.refl s) D2 hD2 hBDs2 i2
                  ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0s) hv0B))
          have hEq0 := hEq v0 hv0s
          rw [e1, e2] at hEq0
          have hidx : j0 = σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2 :=
            ((hstack.stack (cellOf s hs) (hcellOf_spec s hs).1).strictMono
              ⟨bpS ⟨v0, hv0space⟩, hv0B⟩).injective hEq0
          have hval : j0.val =
              (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2).val :=
            congrArg Fin.val hidx
          omega
      refine ⟨s, hs, Ffun s hs D1 hD1 hBDs1 i1, Ffun s hs D2 hD2 hBDs2 i2,
        aff s hs D1 hD1 hBDs1 i1, aff s hs D2 hD2 hBDs2 i2, ?_,
        hFcont s hs D1 hD1 hBDs1 i1, hFcont s hs D2 hD2 hBDs2 i2, hFle, ?_, ?_,
        Or.inl ⟨D1, hD1, hBDs1, i1, rfl, rfl⟩, Or.inl ⟨D2, hD2, hBDs2, i2, rfl, rfl⟩, Or.inl ⟨D1, hD1, hBDs1, i1, D2, hD2, hBDs2, i2, rfl, rfl, rfl, rfl, hidxcond⟩⟩
      · calc C = TauCeti.closedRegionBetween (⇑a0) (⇑b0) (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) := hCeq.symm
          _ = TauCeti.closedRegionBetween (⇑(aff s hs D1 hD1 hBDs1 i1))
              (⇑(aff s hs D2 hD2 hBDs2 i2)) (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) :=
              TauCeti.closedRegionBetween_congr hEqOn_a hEqOn_b
      · intro x hx
        exact haffleHull (fun v hv => (haff s hs D1 hD1 hBDs1 i1 (Finset.mem_coe.mpr hv)).trans_le
          ((hFle v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))).trans
            (haff s hs D2 hD2 hBDs2 i2 (Finset.mem_coe.mpr hv)).symm.le)) hx
      · intro x hx
        obtain ⟨τ, hτhx, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior
          (L0.convexHull_subset_space hs hx)
        obtain ⟨hτ, hxτ⟩ := hτhx
        have hτs : τ ⊆ s := hcarrier hτ hs hxτ hx
        have hxspace : x ∈ K0.space := by
          have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hxτ)
          rwa [hL0space] at hmem
        have hidx : ∀ (y : K0.space),
            y.val ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) →
            bpS y ∈ cellOf τ hτ →
            Ffun s hs D1 hD1 hBDs1 i1 y.val = Ffun s hs D2 hD2 hBDs2 i2 y.val →
            σfun D1 hD1 (cellOf τ hτ) (hcellOf_spec τ hτ).1
                (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D1 hD1 hBDs1) i1 =
              σfun D2 hD2 (cellOf τ hτ) (hcellOf_spec τ hτ).1
                (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D2 hD2 hBDs2) i2 := by
          intro y hyhull hyB hEq
          have e1 := hFvalτ s hs τ hτ hτs D1 hD1 hBDs1 i1 y hyhull hyB
          have e2 := hFvalτ s hs τ hτ hτs D2 hD2 hBDs2 i2 y hyhull hyB
          exact ((hstack.stack (cellOf τ hτ) (hcellOf_spec τ hτ).1).strictMono
            ⟨bpS y, hyB⟩).injective (by rw [← e1, ← e2]; exact hEq)
        constructor
        · intro hae
          have hEqτ : ∀ y ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
              aff s hs D1 hD1 hBDs1 i1 y = aff s hs D2 hD2 hBDs2 i2 y := by
            intro y hy
            exact TauCeti.eq_of_le_of_mem_intrinsicInterior
              (a := (aff s hs D1 hD1 hBDs1 i1).toAffineMap)
              (b := (aff s hs D2 hD2 hBDs2 i2).toAffineMap)
              (fun v hv => (haff s hs D1 hD1 hBDs1 i1
                  (Finset.mem_coe.mpr (hτs (Finset.mem_coe.mp hv)))).trans_le
                ((hFle v (subset_convexHull ℝ _
                    (Finset.mem_coe.mpr (hτs (Finset.mem_coe.mp hv))))).trans
                  (haff s hs D2 hD2 hBDs2 i2
                    (Finset.mem_coe.mpr (hτs (Finset.mem_coe.mp hv)))).symm.le))
              hxτ hae hy
          obtain ⟨v0, hv0τ, hv0space, hv0B⟩ := hcentVertex τ hτ
          have hFv0 : Ffun s hs D1 hD1 hBDs1 i1 v0 = Ffun s hs D2 hD2 hBDs2 i2 v0 := by
            have e1 := haff s hs D1 hD1 hBDs1 i1 (Finset.mem_coe.mpr (hτs hv0τ))
            have e2 := haff s hs D2 hD2 hBDs2 i2 (Finset.mem_coe.mpr (hτs hv0τ))
            rw [← e1, ← e2]
            exact hEqτ v0 (subset_convexHull ℝ _ hv0τ)
          have hidxeq := hidx ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0τ) hv0B hFv0
          exact (hFvalτ s hs τ hτ hτs D1 hD1 hBDs1 i1 ⟨x, hxspace⟩
              (intrinsicInterior_subset hxτ)
              ((hcellOf_spec τ hτ).2 ⟨x, hxspace⟩ hxτ)).trans
            ((congrArg (fun j => θ (cellOf τ hτ) j
                ⟨bpS ⟨x, hxspace⟩, (hcellOf_spec τ hτ).2 ⟨x, hxspace⟩ hxτ⟩) hidxeq).trans
              (hFvalτ s hs τ hτ hτs D2 hD2 hBDs2 i2 ⟨x, hxspace⟩
                (intrinsicInterior_subset hxτ)
                ((hcellOf_spec τ hτ).2 ⟨x, hxspace⟩ hxτ)).symm)
        · intro hFE
          have hidxeq := hidx ⟨x, hxspace⟩ (intrinsicInterior_subset hxτ)
            ((hcellOf_spec τ hτ).2 ⟨x, hxspace⟩ hxτ) hFE
          have hEqInt : ∀ y ∈ intrinsicInterior ℝ
              (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))),
              Ffun s hs D1 hD1 hBDs1 i1 y = Ffun s hs D2 hD2 hBDs2 i2 y := by
            intro y hy
            have hyspace : y ∈ K0.space := by
              have hmem := L0.convexHull_subset_space hτ (intrinsicInterior_subset hy)
              rwa [hL0space] at hmem
            exact (hFvalτ s hs τ hτ hτs D1 hD1 hBDs1 i1 ⟨y, hyspace⟩
                (intrinsicInterior_subset hy)
                ((hcellOf_spec τ hτ).2 ⟨y, hyspace⟩ hy)).trans
              ((congrArg (fun j => θ (cellOf τ hτ) j
                  ⟨bpS ⟨y, hyspace⟩, (hcellOf_spec τ hτ).2 ⟨y, hyspace⟩ hy⟩) hidxeq).trans
                (hFvalτ s hs τ hτ hτs D2 hD2 hBDs2 i2 ⟨y, hyspace⟩
                  (intrinsicInterior_subset hy)
                  ((hcellOf_spec τ hτ).2 ⟨y, hyspace⟩ hy)).symm)
          have hEqHull : Set.EqOn (Ffun s hs D1 hD1 hBDs1 i1)
              (Ffun s hs D2 hD2 hBDs2 i2) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) :=
            hEqOnInt τ hτ
              ((hFcont s hs D1 hD1 hBDs1 i1).mono (convexHull_mono (Finset.coe_subset.mpr hτs)))
              ((hFcont s hs D2 hD2 hBDs2 i2).mono (convexHull_mono (Finset.coe_subset.mpr hτs)))
              hEqInt
          have hEqτ : Set.EqOn (⇑(aff s hs D1 hD1 hBDs1 i1))
              (⇑(aff s hs D2 hD2 hBDs2 i2)) (τ : Set (EuclideanSpace ℝ (Fin N0))) := by
            intro v hv
            have hv' : v ∈ τ := Finset.mem_coe.mp hv
            exact (haff s hs D1 hD1 hBDs1 i1 (Finset.mem_coe.mpr (hτs hv'))).trans
              ((hEqHull (subset_convexHull ℝ _ hv')).trans
                (haff s hs D2 hD2 hBDs2 i2 (Finset.mem_coe.mpr (hτs hv'))).symm)
          have hEqτ' : Set.EqOn (aff s hs D1 hD1 hBDs1 i1).toAffineMap
              (aff s hs D2 hD2 hBDs2 i2).toAffineMap (τ : Set (EuclideanSpace ℝ (Fin N0))) :=
            hEqτ
          exact AffineMap.eqOn_affineSpan hEqτ'
            (convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
              (intrinsicInterior_subset hxτ))
    · -- Parent below, constant above.
      have hBDs1 : cellOf s hs ⊆ closure D1 := hcellTrans t1 ht1 s hs hsub1 D1 hD1 hBD1
      have ha0eq : a0 = aff t1 ht1 D1 hD1 hBD1 i1 := congrArg Prod.snd hpeq1
      have hEqOn_a : Set.EqOn (⇑a0) (⇑(aff s hs D1 hD1 hBDs1 i1))
          (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) := by
        intro x hx
        rw [ha0eq]
        exact haffEqOn s hs t1 ht1 hsub1 D1 hD1 hBD1 hBDs1 i1 hx
      rcases hc2 with hc2 | hc2
      · have hc2n : b0 = ContinuousAffineMap.const ℝ _ C0 := hc2
        have hσlast : (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1).val + 1 =
            k (cellOf s hs) := by
          by_contra hne
          have hlt : (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1).val + 1 <
              k (cellOf s hs) := by
            have h1 := (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1).isLt
            omega
          set j0 : Fin (k (cellOf s hs)) :=
            ⟨(σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1).val + 1, hlt⟩ with hj0def
          have hj0val : j0.val =
              (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1).val + 1 := by
            rw [hj0def]
          have hc0S : (s, aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0) ∈ Sfam := by
            rw [hSfamdef]
            exact Or.inl ⟨hs, s, hs, (cellOf s hs), (hcellOf_spec s hs).1, subset_closure, j0,
              Finset.Subset.refl _, rfl⟩
          have hle1 : ∀ v ∈ s, a0 v ≤
              aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v := by
            intro v hv
            have hvspace : v ∈ K0.space := by
              have hmem := L0.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
              rwa [hL0space] at hmem
            have hselv : ({v} : Finset (EuclideanSpace ℝ (Fin N0))) ∈ L0.faces :=
              (L0.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv)
                (Finset.singleton_nonempty v)
            have hvin : v ∈ intrinsicInterior ℝ
                (convexHull ℝ (({v} : Finset (EuclideanSpace ℝ (Fin N0))) :
                  Set (EuclideanSpace ℝ (Fin N0)))) := by
              rw [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton]
              exact Set.mem_singleton v
            have hvB : bpS ⟨v, hvspace⟩ ∈ cellOf {v} hselv :=
              (hcellOf_spec {v} hselv).2 ⟨v, hvspace⟩ hvin
            refine (hEqOn_a (subset_convexHull ℝ _ hv)).trans_le ?_
            refine (haff s hs D1 hD1 hBDs1 i1 (Finset.mem_coe.mpr hv)).trans_le ?_
            refine (hFvalτ s hs {v} hselv (Finset.singleton_subset_iff.mpr hv) D1 hD1 hBDs1 i1
              ⟨v, hvspace⟩ (subset_convexHull ℝ _ (Finset.mem_singleton_self v)) hvB).trans_le ?_
            refine (congrArg (fun j => θ (cellOf {v} hselv) j ⟨bpS ⟨v, hvspace⟩, hvB⟩)
              (hσcoh D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 (cellOf {v} hselv)
                (hcellOf_spec {v} hselv).1
                (hcellMono s hs {v} hselv (Finset.singleton_subset_iff.mpr hv))
                (hcellTrans s hs {v} hselv (Finset.singleton_subset_iff.mpr hv) D1 hD1 hBDs1)
                i1 ⟨bpS ⟨v, hvspace⟩, hvB⟩)).le.trans ?_
            refine ((((hstack.stack (cellOf {v} hselv) (hcellOf_spec {v} hselv).1).strictMono
                ⟨bpS ⟨v, hvspace⟩, hvB⟩).monotone
              (hσmonoPt (cellOf s hs) (hcellOf_spec s hs).1 (cellOf {v} hselv)
                (hcellOf_spec {v} hselv).1
                (hcellMono s hs {v} hselv (Finset.singleton_subset_iff.mpr hv))
                ⟨bpS ⟨v, hvspace⟩, hvB⟩ _
                j0 (by
                  show (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1).val ≤ j0.val
                  omega))).trans ?_)
            exact ((hFvalτ s hs {v} hselv (Finset.singleton_subset_iff.mpr hv) (cellOf s hs)
                (hcellOf_spec s hs).1 subset_closure j0 ⟨v, hvspace⟩
                (subset_convexHull ℝ _ (Finset.mem_singleton_self v)) hvB).symm.le).trans
              (haff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0
                (Finset.mem_coe.mpr hv)).symm.le
          have hle2 : ∀ v ∈ s,
              aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v ≤ b0 v := by
            intro v hv
            rw [haff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0
              (Finset.mem_coe.mpr hv),
              show b0 v = C0 from congrFun (congrArg DFunLike.coe hc2n) v]
            exact (abs_le.mp (hM s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v
              (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))).2.trans hC0M
          rcases hconsec.eq_or_eq _ hc0S hle1 hle2 with hEq | hEq
          · obtain ⟨v0, hv0s, hv0space, hv0B⟩ := hcentVertex s hs
            have e1 : aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v0 =
                θ (cellOf s hs) j0 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
              (haff s hs _ _ _ _ (Finset.mem_coe.mpr hv0s)).trans
                ((hFvalτ s hs s hs (Finset.Subset.refl s) (cellOf s hs) (hcellOf_spec s hs).1
                    subset_closure j0 ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0s) hv0B).trans
                  (congrArg (fun j => θ (cellOf s hs) j ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)
                    (hσself (cellOf s hs) (hcellOf_spec s hs).1 j0 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)))
            have e2 : a0 v0 =
                θ (cellOf s hs) (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1)
                  ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
              (hEqOn_a (subset_convexHull ℝ _ hv0s)).trans
                ((haff s hs D1 hD1 hBDs1 i1 (Finset.mem_coe.mpr hv0s)).trans
                  (hFvalτ s hs s hs (Finset.Subset.refl s) D1 hD1 hBDs1 i1
                    ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0s) hv0B))
            have hEq0 := hEq v0 hv0s
            rw [e1, e2] at hEq0
            have hidx : j0 = σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1 :=
              ((hstack.stack (cellOf s hs) (hcellOf_spec s hs).1).strictMono
                ⟨bpS ⟨v0, hv0space⟩, hv0B⟩).injective hEq0
            have hval : j0.val =
                (σfun D1 hD1 (cellOf s hs) (hcellOf_spec s hs).1 hBDs1 i1).val :=
              congrArg Fin.val hidx
            omega
          · obtain ⟨v0, hv0s, hv0space, hv0B⟩ := hcentVertex s hs
            have e1 : aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v0 =
                θ (cellOf s hs) j0 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
              (haff s hs _ _ _ _ (Finset.mem_coe.mpr hv0s)).trans
                ((hFvalτ s hs s hs (Finset.Subset.refl s) (cellOf s hs) (hcellOf_spec s hs).1
                    subset_closure j0 ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0s) hv0B).trans
                  (congrArg (fun j => θ (cellOf s hs) j ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)
                    (hσself (cellOf s hs) (hcellOf_spec s hs).1 j0 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)))
            have e2 : b0 v0 = C0 := congrFun (congrArg DFunLike.coe hc2n) v0
            have hEq0 := hEq v0 hv0s
            rw [e1, e2] at hEq0
            have hle3 : aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v0 ≤ M :=
              (haff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0
                (Finset.mem_coe.mpr hv0s)).le.trans
                (abs_le.mp (hM s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v0
                  (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv0s)))).2
            linarith [hC0gt]
        refine ⟨s, hs, Ffun s hs D1 hD1 hBDs1 i1, fun _ => C0,
          aff s hs D1 hD1 hBDs1 i1, b0, ?_,
          hFcont s hs D1 hD1 hBDs1 i1, continuousOn_const,
          fun x hx => (abs_le.mp (hM s hs D1 hD1 hBDs1 i1 x hx)).2.trans hC0M, ?_, ?_,
          Or.inl ⟨D1, hD1, hBDs1, i1, rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, hc2n⟩), Or.inr (Or.inr (Or.inl ⟨D1, hD1, hBDs1, i1, rfl, rfl, rfl, hc2n, hσlast⟩))⟩
        · exact hCeq.symm.trans (TauCeti.closedRegionBetween_congr hEqOn_a (fun x _ => rfl))
        · intro x hx
          refine haffleHull (fun v hv => ?_) hx
          have e1 : b0 v = C0 := congrFun (congrArg DFunLike.coe hc2n) _
          exact (haff s hs D1 hD1 hBDs1 i1 (Finset.mem_coe.mpr hv)).trans_le
            (((abs_le.mp (hM s hs D1 hD1 hBDs1 i1 v
              (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))).2.trans hC0M).trans e1.symm.le)
        · intro x hx
          constructor
          · intro hae
            exfalso
            have e1 : b0 x = C0 := congrFun (congrArg DFunLike.coe hc2n) _
            have e2 : |aff s hs D1 hD1 hBDs1 i1 x| ≤ M :=
              haffAbsHull (fun v hv => by
                rw [haff s hs D1 hD1 hBDs1 i1 (Finset.mem_coe.mpr hv)]
                exact hM s hs D1 hD1 hBDs1 i1 v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))) hx
            linarith [(abs_le.mp e2).2, e1, hae, hC0gt]
          · intro hFE
            exfalso
            have e1 : Ffun s hs D1 hD1 hBDs1 i1 x = C0 := hFE
            have e2 := (abs_le.mp (hM s hs D1 hD1 hBDs1 i1 x hx)).2
            linarith [hC0gt]
      · exfalso
        have hc2n : b0 = ContinuousAffineMap.const ℝ _ (-C0) := hc2
        obtain ⟨v0, hv0⟩ := L0.nonempty_of_mem_faces hs
        have e1 : a0 v0 = Ffun s hs D1 hD1 hBDs1 i1 v0 :=
          (hEqOn_a (subset_convexHull ℝ _ hv0)).trans
            (haff s hs D1 hD1 hBDs1 i1 (Finset.mem_coe.mpr hv0))
        have e2 : b0 v0 = -C0 := congrFun (congrArg DFunLike.coe hc2n) _
        have e3 := (abs_le.mp (hM s hs D1 hD1 hBDs1 i1 v0
          (subset_convexHull ℝ _ hv0))).1
        have e4 := hconsec.le v0 hv0
        linarith [hC0gt]
    · -- Constant below, parent above.
      have hBDs2 : cellOf s hs ⊆ closure D2 := hcellTrans t2 ht2 s hs hsub2 D2 hD2 hBD2
      have hb0eq : b0 = aff t2 ht2 D2 hD2 hBD2 i2 := congrArg Prod.snd hpeq2
      have hEqOn_b : Set.EqOn (⇑b0) (⇑(aff s hs D2 hD2 hBDs2 i2))
          (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0)))) := by
        intro x hx
        rw [hb0eq]
        exact haffEqOn s hs t2 ht2 hsub2 D2 hD2 hBD2 hBDs2 i2 hx
      rcases hc1 with hc1 | hc1
      · exfalso
        have hc1n : a0 = ContinuousAffineMap.const ℝ _ C0 := hc1
        obtain ⟨v0, hv0⟩ := L0.nonempty_of_mem_faces hs
        have e1 : a0 v0 = C0 := congrFun (congrArg DFunLike.coe hc1n) _
        have e2 : b0 v0 = Ffun s hs D2 hD2 hBDs2 i2 v0 :=
          (hEqOn_b (subset_convexHull ℝ _ hv0)).trans
            (haff s hs D2 hD2 hBDs2 i2 (Finset.mem_coe.mpr hv0))
        have e3 := (abs_le.mp (hM s hs D2 hD2 hBDs2 i2 v0
          (subset_convexHull ℝ _ hv0))).2
        have e4 := hconsec.le v0 hv0
        linarith [hC0gt]
      · have hc1n : a0 = ContinuousAffineMap.const ℝ _ (-C0) := hc1
        have hσzero : σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2 =
            ⟨0, lt_of_le_of_lt (Nat.zero_le _)
              (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2).isLt⟩ := by
          by_contra hne
          have hpos : 0 < (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2).val := by
            by_contra hz
            push_neg at hz
            exact hne (Fin.eq_of_val_eq (Nat.eq_zero_of_le_zero hz))
          set j0 : Fin (k (cellOf s hs)) :=
            ⟨0, lt_of_le_of_lt (Nat.zero_le _)
              (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2).isLt⟩ with hj0def
          have hj0val : j0.val = 0 := by rw [hj0def]
          have hc0S : (s, aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0) ∈ Sfam := by
            rw [hSfamdef]
            exact Or.inl ⟨hs, s, hs, (cellOf s hs), (hcellOf_spec s hs).1, subset_closure, j0,
              Finset.Subset.refl _, rfl⟩
          have hle1 : ∀ v ∈ s, a0 v ≤
              aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v := by
            intro v hv
            have e1 : a0 v = -C0 := congrFun (congrArg DFunLike.coe hc1n) v
            rw [e1, haff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0
              (Finset.mem_coe.mpr hv)]
            exact (neg_le_neg hC0M).trans
              (abs_le.mp (hM s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v
                (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))).1
          have hle2 : ∀ v ∈ s,
              aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v ≤ b0 v := by
            intro v hv
            have hvspace : v ∈ K0.space := by
              have hmem := L0.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
              rwa [hL0space] at hmem
            have hselv : ({v} : Finset (EuclideanSpace ℝ (Fin N0))) ∈ L0.faces :=
              (L0.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv)
                (Finset.singleton_nonempty v)
            have hvin : v ∈ intrinsicInterior ℝ
                (convexHull ℝ (({v} : Finset (EuclideanSpace ℝ (Fin N0))) :
                  Set (EuclideanSpace ℝ (Fin N0)))) := by
              rw [Finset.coe_singleton, convexHull_singleton, intrinsicInterior_singleton]
              exact Set.mem_singleton v
            have hvB : bpS ⟨v, hvspace⟩ ∈ cellOf {v} hselv :=
              (hcellOf_spec {v} hselv).2 ⟨v, hvspace⟩ hvin
            refine (haff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0
              (Finset.mem_coe.mpr hv)).trans_le ?_
            refine (hFvalτ s hs {v} hselv (Finset.singleton_subset_iff.mpr hv) (cellOf s hs)
              (hcellOf_spec s hs).1 subset_closure j0 ⟨v, hvspace⟩
              (subset_convexHull ℝ _ (Finset.mem_singleton_self v)) hvB).trans_le ?_
            refine ((((hstack.stack (cellOf {v} hselv) (hcellOf_spec {v} hselv).1).strictMono
                ⟨bpS ⟨v, hvspace⟩, hvB⟩).monotone
              (hσmonoPt (cellOf s hs) (hcellOf_spec s hs).1 (cellOf {v} hselv)
                (hcellOf_spec {v} hselv).1
                (hcellMono s hs {v} hselv (Finset.singleton_subset_iff.mpr hv))
                ⟨bpS ⟨v, hvspace⟩, hvB⟩ j0
                (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2)
                (by
                  show j0.val ≤ (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2).val
                  omega))).trans ?_)
            refine (congrArg (fun j => θ (cellOf {v} hselv) j ⟨bpS ⟨v, hvspace⟩, hvB⟩)
              (hσcoh D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 (cellOf {v} hselv)
                (hcellOf_spec {v} hselv).1
                (hcellMono s hs {v} hselv (Finset.singleton_subset_iff.mpr hv))
                (hcellTrans s hs {v} hselv (Finset.singleton_subset_iff.mpr hv) D2 hD2 hBDs2)
                i2 ⟨bpS ⟨v, hvspace⟩, hvB⟩)).symm.le.trans ?_
            exact ((hFvalτ s hs {v} hselv (Finset.singleton_subset_iff.mpr hv) D2 hD2 hBDs2 i2
              ⟨v, hvspace⟩ (subset_convexHull ℝ _ (Finset.mem_singleton_self v)) hvB).symm.le).trans
              ((haff s hs D2 hD2 hBDs2 i2 (Finset.mem_coe.mpr hv)).symm.le.trans
                (hEqOn_b (subset_convexHull ℝ _ hv)).symm.le)
          rcases hconsec.eq_or_eq _ hc0S hle1 hle2 with hEq | hEq
          · obtain ⟨v0, hv0s, hv0space, hv0B⟩ := hcentVertex s hs
            have e1 : aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v0 =
                θ (cellOf s hs) j0 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
              (haff s hs _ _ _ _ (Finset.mem_coe.mpr hv0s)).trans
                ((hFvalτ s hs s hs (Finset.Subset.refl s) (cellOf s hs) (hcellOf_spec s hs).1
                    subset_closure j0 ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0s) hv0B).trans
                  (congrArg (fun j => θ (cellOf s hs) j ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)
                    (hσself (cellOf s hs) (hcellOf_spec s hs).1 j0 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)))
            have e2 : a0 v0 = -C0 := congrFun (congrArg DFunLike.coe hc1n) v0
            have hEq0 := hEq v0 hv0s
            rw [e1, e2] at hEq0
            have hle3 : aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v0 ≤ M :=
              (haff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0
                (Finset.mem_coe.mpr hv0s)).le.trans
                (abs_le.mp (hM s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v0
                  (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv0s)))).2
            have hge3 : -M ≤ aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v0 :=
              (abs_le.mp (hM s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v0
                (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv0s)))).1.trans
                (haff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0
                  (Finset.mem_coe.mpr hv0s)).symm.le
            linarith [hC0gt]
          · obtain ⟨v0, hv0s, hv0space, hv0B⟩ := hcentVertex s hs
            have e1 : aff s hs (cellOf s hs) (hcellOf_spec s hs).1 subset_closure j0 v0 =
                θ (cellOf s hs) j0 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
              (haff s hs _ _ _ _ (Finset.mem_coe.mpr hv0s)).trans
                ((hFvalτ s hs s hs (Finset.Subset.refl s) (cellOf s hs) (hcellOf_spec s hs).1
                    subset_closure j0 ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0s) hv0B).trans
                  (congrArg (fun j => θ (cellOf s hs) j ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)
                    (hσself (cellOf s hs) (hcellOf_spec s hs).1 j0 ⟨bpS ⟨v0, hv0space⟩, hv0B⟩)))
            have e2 : b0 v0 =
                θ (cellOf s hs) (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2)
                  ⟨bpS ⟨v0, hv0space⟩, hv0B⟩ :=
              (hEqOn_b (subset_convexHull ℝ _ hv0s)).trans
                ((haff s hs D2 hD2 hBDs2 i2 (Finset.mem_coe.mpr hv0s)).trans
                  (hFvalτ s hs s hs (Finset.Subset.refl s) D2 hD2 hBDs2 i2
                    ⟨v0, hv0space⟩ (subset_convexHull ℝ _ hv0s) hv0B))
            have hEq0 := hEq v0 hv0s
            rw [e1, e2] at hEq0
            have hidx : j0 = σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2 :=
              ((hstack.stack (cellOf s hs) (hcellOf_spec s hs).1).strictMono
                ⟨bpS ⟨v0, hv0space⟩, hv0B⟩).injective hEq0
            have hval : j0.val =
                (σfun D2 hD2 (cellOf s hs) (hcellOf_spec s hs).1 hBDs2 i2).val :=
              congrArg Fin.val hidx
            omega
        refine ⟨s, hs, fun _ => -C0, Ffun s hs D2 hD2 hBDs2 i2,
          a0, aff s hs D2 hD2 hBDs2 i2, ?_,
          continuousOn_const, hFcont s hs D2 hD2 hBDs2 i2,
          fun x hx => (neg_le_neg hC0M).trans
            (abs_le.mp (hM s hs D2 hD2 hBDs2 i2 x hx)).1, ?_, ?_,
          Or.inr (Or.inr ⟨rfl, hc1n⟩), Or.inl ⟨D2, hD2, hBDs2, i2, rfl, rfl⟩, Or.inr (Or.inl ⟨D2, hD2, hBDs2, i2, rfl, rfl, hc1n, rfl, hσzero⟩)⟩
        · exact hCeq.symm.trans (TauCeti.closedRegionBetween_congr (fun x _ => rfl) hEqOn_b)
        · intro x hx
          refine haffleHull (fun v hv => ?_) hx
          have e1 : a0 v = -C0 := congrFun (congrArg DFunLike.coe hc1n) _
          exact e1.trans_le
            (((neg_le_neg hC0M).trans (abs_le.mp (hM s hs D2 hD2 hBDs2 i2 v
              (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))).1).trans
              (haff s hs D2 hD2 hBDs2 i2 (Finset.mem_coe.mpr hv)).symm.le)
        · intro x hx
          constructor
          · intro hae
            exfalso
            have e1 : a0 x = -C0 := congrFun (congrArg DFunLike.coe hc1n) _
            have e2 : |aff s hs D2 hD2 hBDs2 i2 x| ≤ M :=
              haffAbsHull (fun v hv => by
                rw [haff s hs D2 hD2 hBDs2 i2 (Finset.mem_coe.mpr hv)]
                exact hM s hs D2 hD2 hBDs2 i2 v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))) hx
            linarith [(abs_le.mp e2).1, e1, hae, hC0gt]
          · intro hFE
            exfalso
            have e1 : (-C0 : ℝ) = Ffun s hs D2 hD2 hBDs2 i2 x := hFE
            have e2 := (abs_le.mp (hM s hs D2 hD2 hBDs2 i2 x hx)).1
            linarith [hC0gt]
    · -- Both constant.
      rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2
      · exfalso
        have hc1n : a0 = ContinuousAffineMap.const ℝ _ C0 := hc1
        have hc2n : b0 = ContinuousAffineMap.const ℝ _ C0 := hc2
        obtain ⟨v1, hv1, hlt⟩ := hconsec.exists_lt
        have e3 : a0 v1 = C0 := congrFun (congrArg DFunLike.coe hc1n) _
        have e4 : b0 v1 = C0 := congrFun (congrArg DFunLike.coe hc2n) _
        linarith
      · exfalso
        have hc1n : a0 = ContinuousAffineMap.const ℝ _ C0 := hc1
        have hc2n : b0 = ContinuousAffineMap.const ℝ _ (-C0) := hc2
        obtain ⟨v0, hv0⟩ := L0.nonempty_of_mem_faces hs
        have e1 : a0 v0 = C0 := congrFun (congrArg DFunLike.coe hc1n) _
        have e2 : b0 v0 = -C0 := congrFun (congrArg DFunLike.coe hc2n) _
        have e4 := hconsec.le v0 hv0
        linarith [hC0pos]
      · have hc1n : a0 = ContinuousAffineMap.const ℝ _ (-C0) := hc1
        have hc2n : b0 = ContinuousAffineMap.const ℝ _ C0 := hc2
        refine ⟨s, hs, fun _ => -C0, fun _ => C0, a0, b0, hCeq.symm,
          continuousOn_const, continuousOn_const,
          fun x _ => neg_le_self hC0nn, ?_, ?_,
          Or.inr (Or.inr ⟨rfl, hc1n⟩), Or.inr (Or.inl ⟨rfl, hc2n⟩), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
        · intro x hx
          refine haffleHull (fun v hv => ?_) hx
          have e1 : a0 v = -C0 := congrFun (congrArg DFunLike.coe hc1n) _
          have e2 : b0 v = C0 := congrFun (congrArg DFunLike.coe hc2n) _
          rw [e1, e2]
          exact neg_le_self hC0nn
        · intro x hx
          constructor
          · intro hae
            exfalso
            have e1 : a0 x = -C0 := congrFun (congrArg DFunLike.coe hc1n) _
            have e2 : b0 x = C0 := congrFun (congrArg DFunLike.coe hc2n) _
            linarith [hC0pos]
          · intro hFE
            exfalso
            have e1 : (-C0 : ℝ) = C0 := hFE
            linarith [hC0pos]
      · exfalso
        have hc1n : a0 = ContinuousAffineMap.const ℝ _ (-C0) := hc1
        have hc2n : b0 = ContinuousAffineMap.const ℝ _ (-C0) := hc2
        obtain ⟨v1, hv1, hlt⟩ := hconsec.exists_lt
        have e3 : a0 v1 = -C0 := congrFun (congrArg DFunLike.coe hc1n) _
        have e4 : b0 v1 = -C0 := congrFun (congrArg DFunLike.coe hc2n) _
        linarith

end HodgeAtoms
