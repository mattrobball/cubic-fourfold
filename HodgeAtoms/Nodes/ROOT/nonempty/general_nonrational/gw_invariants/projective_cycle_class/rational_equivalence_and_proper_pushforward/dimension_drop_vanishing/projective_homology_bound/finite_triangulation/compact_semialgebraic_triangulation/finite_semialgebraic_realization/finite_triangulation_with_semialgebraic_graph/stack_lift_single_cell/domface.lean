module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
public import TauCeti.Analysis.Convex.RegionBetween
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.Analysis.Convex.Function.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.vertinterp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.vertinterp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.carrier

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftDomFace {n N0 : ℕ} {C0 : ℝ}
    {𝒟 : Set (Set (Fin n → ℝ))} {k : Set (Fin n → ℝ) → ℕ}
    {θ : ∀ D : Set (Fin n → ℝ), Fin (k D) → D → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)}
    {Dom : ↥𝒟 → Set (EuclideanSpace ℝ (Fin N0) × ℝ)}
    {L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0) × ℝ)}
    {L0 K0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    {Sfam : Set (Finset (EuclideanSpace ℝ (Fin N0)) × (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ))}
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
    {sC : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → Finset (EuclideanSpace ℝ (Fin N0))}
    {F1C F2C : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → EuclideanSpace ℝ (Fin N0) → ℝ}
    {aC bC : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)}
    {Φ : EuclideanSpace ℝ (Fin N0) × ℝ → EuclideanSpace ℝ (Fin N0) × ℝ}
    {bpS : K0.space → (Fin n → ℝ)} {bpE : EuclideanSpace ℝ (Fin N0) → (Fin n → ℝ)}
    (hL0space : L0.space = K0.space)
    (hsC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam), sC C hC ∈ L0.faces)
    (hCeqC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      C = TauCeti.closedRegionBetween (⇑(aC C hC)) (⇑(bC C hC))
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (haffleC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) →
        (aC C hC) x ≤ (bC C hC) x)
    (hcollapseC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) →
        ((aC C hC) x = (bC C hC) x ↔ F1C C hC x = F2C C hC x))
    (hLfaces : ∀ t ∈ L.faces, ∃ C ∈ TauCeti.rectilinearCells Sfam,
      (t : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ⊆ C)
    (hBoxOfL : ∀ p : EuclideanSpace ℝ (Fin N0) × ℝ, p ∈ L.space →
      p.1 ∈ L0.space ∧ p.2 ∈ Set.Icc (-C0) C0)
    (hΦfst : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ), p.1 ∈ L0.space →
      p.2 ∈ Set.Icc (-C0) C0 → (Φ p).1 = p.1)
    (hΦcell : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p ∈ C → Φ p = vertInterp (F1C C hC) (F2C C hC) (⇑(aC C hC)) (⇑(bC C hC)) p)
    (hΦmemTC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p ∈ C → Φ p ∈ TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (hCanonCell : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ sC C hC),
      ∃ L1 L2 : Fin (k (cellOf τ hτ) + 2),
        L1.val ≤ L2.val ∧ L2.val ≤ L1.val + 1 ∧
        Set.EqOn (F1C C hC) (Fext τ hτ L1) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (F2C C hC) (Fext τ hτ L2) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (⇑(aC C hC)) (⇑(Aext τ hτ L1)) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (⇑(bC C hC)) (⇑(Aext τ hτ L2)) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
    (hcellOf_spec : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      cellOf τ hτ ∈ 𝒟 ∧ ∀ x : K0.space,
        x.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
          bpS x ∈ cellOf τ hτ)
    (hbpE : ∀ (x : EuclideanSpace ℝ (Fin N0)) (hx : x ∈ K0.space), bpE x = bpS ⟨x, hx⟩)
    (hFint : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf τ hτ ⊆ closure D) (i : Fin (k D))
        (x : K0.space),
        (hx : x.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))) →
        Ffun τ hτ D hD hBD i x.val = θ (cellOf τ hτ)
          (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBD i)
          ⟨bpS x, (hcellOf_spec τ hτ).2 x hx⟩)
    (hσself : ∀ (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟) (j : Fin (k B)) (x : B),
      σfun B hB B hB subset_closure j = j)
    (hFextMid : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val ≠ 0)
        (hi2 : i.val ≠ k (cellOf τ hτ) + 1) (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ i x = Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
        (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x)
    (hFextStrict : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (y : K0.space)
        (hy : y.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
        (i j : Fin (k (cellOf τ hτ) + 2)), i < j → Fext τ hτ i y.val < Fext τ hτ j y.val)
    (hFextMono : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (i j : Fin (k (cellOf τ hτ) + 2)), i.val ≤ j.val →
        ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
          Fext τ hτ i x ≤ Fext τ hτ j x)
    (hstack : BoundaryMatchingSemialgebraicStacks 𝒟 k θ)
    (hFval : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D))
      (x : K0.space) (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟)
      (hsub : B ⊆ closure (cellOf t ht)) (hxB : bpS x ∈ B)
      (hxhull : x.val ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0)))),
      Ffun t ht D hD hBD i x.val = θ B
        (σfun (cellOf t ht) (hcellOf_spec t ht).1 B hB hsub
          (σfun D hD (cellOf t ht) (hcellOf_spec t ht).1 hBD i)) ⟨bpS x, hxB⟩)
    (hcellMono : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (h : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0)))),
      cellOf s hs ⊆ closure (cellOf t ht))
    (hσcoh : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (Bs : Set (Fin n → ℝ)) (hBs : Bs ∈ 𝒟)
      (hsubD : Bs ⊆ closure D) (Bτ : Set (Fin n → ℝ)) (hBτ : Bτ ∈ 𝒟)
      (hsubBs : Bτ ⊆ closure Bs) (hsubDτ : Bτ ⊆ closure D) (i : Fin (k D)) (x : Bτ),
      σfun D hD Bτ hBτ hsubDτ i = σfun Bs hBs Bτ hBτ hsubBs (σfun D hD Bs hBs hsubD i))
    (hcellTrans : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (h : (s : Set (EuclideanSpace ℝ (Fin N0))) ⊆ (t : Set (EuclideanSpace ℝ (Fin N0))))
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D),
      cellOf s hs ⊆ closure D)
    (hFvalτ : ∀ (s : Finset (EuclideanSpace ℝ (Fin N0))) (hs : s ∈ L0.faces)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ s)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBDs : cellOf s hs ⊆ closure D) (i : Fin (k D))
      (y : K0.space) (hyhull : y.val ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))
      (hyB : bpS y ∈ cellOf τ hτ),
      Ffun s hs D hD hBDs i y.val = θ (cellOf τ hτ)
        (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1
          (hcellTrans s hs τ hτ (Finset.coe_subset.mpr hτs) D hD hBDs) i) ⟨bpS y, hyB⟩)
    (hDomiff : ∀ (D : ↥𝒟) (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      q ∈ Dom D ↔ q ∈ L.space ∧ Fin.cons (Φ q).2 (bpE q.1) ∈
        closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells D.val (θ D.val)))
    (hWUdecomp : ∀ (D : ↥𝒟) (w : Fin (n + 1) → ℝ),
      w ∈ closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
        ⋃₀ TauCeti.stackCells D.val (θ D.val)) ↔
      ∃ E ∈ TauCeti.stackCells D.val (θ D.val), E ⊆ u '' (WithLp.toLp 2 ⁻¹' A) ∧
        w ∈ closure E)
    (hClosureSector : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure D) (s : Fin (k D + 1)) (w : Fin (n + 1) → ℝ),
      w ∈ closure (TauCeti.cylinder D '' TauCeti.sectorSet (θ D) s) →
      ∀ (htail : Fin.tail w ∈ B),
      (∀ i : Fin (k D), i.castSucc < s →
        θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩ ≤ w 0) ∧
      (∀ i : Fin (k D), s ≤ i.castSucc →
        w 0 ≤ θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩))
    (hClosureSection : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure D) (i : Fin (k D)) (w : Fin (n + 1) → ℝ),
      w ∈ closure (TauCeti.cylinder D '' TauCeti.sectionSet (θ D) i) →
      ∀ (htail : Fin.tail w ∈ B),
      w 0 = θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩)
    (hClosureBandSector : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure D) (s : Fin (k D + 1)) (w : Fin (n + 1) → ℝ)
      (htail : Fin.tail w ∈ B),
      (∀ i : Fin (k D), i.castSucc < s →
        θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩ ≤ w 0) →
      (∀ i : Fin (k D), s ≤ i.castSucc →
        w 0 ≤ θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩) →
      w ∈ closure (TauCeti.cylinder D '' TauCeti.sectorSet (θ D) s))
    (hClosureBandSection : ∀ (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (B : Set (Fin n → ℝ))
      (hB : B ∈ 𝒟) (hsub : B ⊆ closure D) (i : Fin (k D)) (w : Fin (n + 1) → ℝ)
      (htail : Fin.tail w ∈ B),
      w 0 = θ B (σfun D hD B hB hsub i) ⟨Fin.tail w, htail⟩ →
      w ∈ closure (TauCeti.cylinder D '' TauCeti.sectionSet (θ D) i)) :
    ∀ (D : ↥𝒟) (σ : Finset (EuclideanSpace ℝ (Fin N0) × ℝ)) (hσ : σ ∈ L.faces)
      (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) →
      p ∈ Dom D → convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ⊆ Dom D := by
  intro D σ hσ p hp hpD q hq
  have hCarrierMono := stackLiftCarrierMono (L := L) sC hsC aC bC hCeqC
  obtain ⟨C', hC', hσC'⟩ := hLfaces σ hσ
  have hC'conv : Convex ℝ C' := by
    rw [hCeqC C' hC']
    exact ConvexOn.convex_closedRegionBetween
      ((aC C' hC').toAffineMap.convexOn (convex_convexHull ℝ _))
      ((bC C' hC').toAffineMap.concaveOn (convex_convexHull ℝ _))
  have hhullC' : convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ⊆ C' :=
    hC'conv.convexHull_subset_iff.2 hσC'
  have hpC' : p ∈ C' := hhullC' (intrinsicInterior_subset hp)
  have hqC' : q ∈ C' := hhullC' hq
  have hpL : p ∈ L.space := ((hDomiff D p).mp hpD).1
  have hqL : q ∈ L.space := L.convexHull_subset_space hσ hq
  obtain ⟨hp1L0, hp2box⟩ := hBoxOfL p hpL
  obtain ⟨hq1L0, hq2box⟩ := hBoxOfL q hqL
  have hp1hull : p.1 ∈ convexHull ℝ ((sC C' hC') : Set (EuclideanSpace ℝ (Fin N0))) := by
    have hcc := hpC'
    rw [hCeqC C' hC'] at hcc
    exact (TauCeti.mem_closedRegionBetween.mp hcc).1
  obtain ⟨τ0, hτ0, hτ0s, hpτ0⟩ :=
    Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior
      (hsC C' hC') hp1hull
  have hq1τ0 : q.1 ∈ convexHull ℝ ((τ0 : Set (EuclideanSpace ℝ (Fin N0)))) :=
    hCarrierMono σ hσ p q hp hq C' hC' hσC' τ0 hτ0 hτ0s hpτ0
  obtain ⟨τq, hτq, hτqτ0, hqτq⟩ :=
    Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior
      hτ0 hq1τ0
  have hτqs : τq ⊆ sC C' hC' := hτqτ0.trans hτ0s
  set B0 := cellOf τ0 hτ0 with hB0def
  set B1 := cellOf τq hτq with hB1def
  have hB0k : k B0 = k (cellOf τ0 hτ0) := rfl
  have hB0D : B0 ∈ 𝒟 := (hcellOf_spec τ0 hτ0).1
  have hB1D : B1 ∈ 𝒟 := (hcellOf_spec τq hτq).1
  have hp1K : p.1 ∈ K0.space := by rw [← hL0space]; exact hp1L0
  have hq1K : q.1 ∈ K0.space := by rw [← hL0space]; exact hq1L0
  have hbpEp : bpE p.1 ∈ B0 := by
    rw [hbpE p.1 hp1K]
    exact (hcellOf_spec τ0 hτ0).2 ⟨p.1, hp1K⟩ hpτ0
  have hbpEq : bpE q.1 ∈ B1 := by
    rw [hbpE q.1 hq1K]
    exact (hcellOf_spec τq hτq).2 ⟨q.1, hq1K⟩ hqτq
  have hΦp1 : (Φ p).1 = p.1 := hΦfst p hp1L0 hp2box
  have hΦq1 : (Φ q).1 = q.1 := hΦfst q hq1L0 hq2box
  have hwp : Fin.cons (Φ p).2 (bpE p.1) ∈ closure
      ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells D.val (θ D.val)) :=
    ((hDomiff D p).mp hpD).2
  obtain ⟨E, hE, hEsub, hwpE⟩ := (hWUdecomp D _).1 hwp
  have htailE : ∀ z ∈ E, Fin.tail z ∈ closure D.val :=
    fun z hz => subset_closure (TauCeti.tail_mem_of_mem_stackCells hE hz)
  have hbpEclosure : bpE p.1 ∈ closure D.val := by
    have hcont : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) := by
      simpa using continuous_id.finTail
    have hcl : closure E ⊆ Fin.tail ⁻¹' closure D.val :=
      closure_minimal htailE (isClosed_closure.preimage hcont)
    have hmem := hcl hwpE
    simpa using hmem
  have hB0sub : B0 ⊆ closure D.val :=
    hstack.frontier D.val D.property B0 hB0D ⟨bpE p.1, hbpEp, hbpEclosure⟩
  have hB1subB0 : B1 ⊆ closure B0 :=
    hcellMono τ0 hτ0 τq hτq (Finset.coe_subset.mpr hτqτ0)
  have hB1sub : B1 ⊆ closure D.val := by
    have h := hB1subB0.trans (closure_mono hB0sub)
    rwa [closure_closure] at h
  have hΦpband := hΦmemTC C' hC' p hpC'
  have hΦqband := hΦmemTC C' hC' q hqC'
  rw [TauCeti.mem_closedRegionBetween] at hΦpband hΦqband
  rw [hΦp1] at hΦpband
  rw [hΦq1] at hΦqband
  obtain ⟨L1, L2, hLle, hL2le, hF1eq0, hF2eq0, -, -⟩ := hCanonCell C' hC' τ0 hτ0 hτ0s
  have hp1τ0hull : p.1 ∈ convexHull ℝ ((τ0 : Set (EuclideanSpace ℝ (Fin N0)))) :=
    intrinsicInterior_subset hpτ0
  have hF1p : F1C C' hC' p.1 = Fext τ0 hτ0 L1 p.1 := hF1eq0 hp1τ0hull
  have hF2p : F2C C' hC' p.1 = Fext τ0 hτ0 L2 p.1 := hF2eq0 hp1τ0hull
  have hF1q : F1C C' hC' q.1 = Fext τ0 hτ0 L1 q.1 := hF1eq0 hq1τ0
  have hF2q : F2C C' hC' q.1 = Fext τ0 hτ0 L2 q.1 := hF2eq0 hq1τ0
  have hθp : ∀ i : Fin (k D.val),
      θ B0 (σfun D.val D.property B0 hB0D hB0sub i) ⟨bpE p.1, hbpEp⟩ =
        Fext τ0 hτ0 ⟨(σfun D.val D.property B0 hB0D hB0sub i).val + 1,
          by have h1 := (σfun D.val D.property B0 hB0D hB0sub i).isLt; omega⟩ p.1 := by
    intro i
    set σi := σfun D.val D.property B0 hB0D hB0sub i with hσidef
    have hmid : Fext τ0 hτ0 ⟨σi.val + 1,
          by have h1 := σi.isLt; omega⟩ p.1 =
        Ffun τ0 hτ0 B0 hB0D subset_closure σi p.1 := by
      have h := hFextMid τ0 hτ0 ⟨σi.val + 1, by have h1 := σi.isLt; omega⟩
        (by simp) (by have h1 := σi.isLt; show σi.val + 1 ≠ k (cellOf τ0 hτ0) + 1; omega) p.1
      have hidx : (⟨σi.val + 1 - 1, by have h1 := σi.isLt; omega⟩ :
          Fin (k B0)) = σi := Fin.ext (by show σi.val + 1 - 1 = σi.val; omega)
      exact h.trans (congrArg (fun j => Ffun τ0 hτ0 B0 hB0D subset_closure j p.1) hidx)
    have step2 : Ffun τ0 hτ0 B0 hB0D subset_closure σi p.1 =
        θ B0 σi ⟨bpE p.1, hbpEp⟩ := by
      rw [hFint τ0 hτ0 B0 hB0D subset_closure σi ⟨p.1, hp1K⟩ hpτ0,
        hσself B0 hB0D σi ⟨bpS ⟨p.1, hp1K⟩, (hcellOf_spec τ0 hτ0).2 ⟨p.1, hp1K⟩ hpτ0⟩]
      exact congrArg (θ B0 σi) (Subtype.ext (hbpE p.1 hp1K).symm)
    exact step2.symm.trans hmid.symm
  have hθq : ∀ i : Fin (k D.val),
      θ B1 (σfun D.val D.property B1 hB1D hB1sub i) ⟨bpE q.1, hbpEq⟩ =
        Fext τ0 hτ0 ⟨(σfun D.val D.property B0 hB0D hB0sub i).val + 1,
          by have h1 := (σfun D.val D.property B0 hB0D hB0sub i).isLt; omega⟩ q.1 := by
    intro i
    set σi := σfun D.val D.property B0 hB0D hB0sub i with hσidef
    have hB1mem : bpS ⟨q.1, hq1K⟩ ∈ B1 :=
      (hcellOf_spec τq hτq).2 ⟨q.1, hq1K⟩ hqτq
    have step1 : θ B1 (σfun D.val D.property B1 hB1D hB1sub i) ⟨bpE q.1, hbpEq⟩ =
        θ B1 (σfun D.val D.property B1 hB1D hB1sub i) ⟨bpS ⟨q.1, hq1K⟩, hB1mem⟩ :=
      congrArg _ (Subtype.ext (hbpE q.1 hq1K))
    have step2 : θ B1 (σfun D.val D.property B1 hB1D hB1sub i) ⟨bpS ⟨q.1, hq1K⟩, hB1mem⟩ =
        Ffun τ0 hτ0 D.val D.property hB0sub i q.1 :=
      (hFvalτ τ0 hτ0 τq hτq hτqτ0 D.val D.property hB0sub i ⟨q.1, hq1K⟩ (intrinsicInterior_subset hqτq) hB1mem).symm
    have step3 : Ffun τ0 hτ0 D.val D.property hB0sub i q.1 =
        Ffun τ0 hτ0 (cellOf τ0 hτ0) (hcellOf_spec τ0 hτ0).1 subset_closure σi q.1 := by
      refine (hFvalτ τ0 hτ0 τq hτq hτqτ0 D.val D.property hB0sub i
        ⟨q.1, hq1K⟩ (intrinsicInterior_subset hqτq) hB1mem).trans ?_
      rw [hFval τ0 hτ0 (cellOf τ0 hτ0) (hcellOf_spec τ0 hτ0).1 subset_closure σi
        ⟨q.1, hq1K⟩ B1 hB1D hB1subB0 hB1mem hq1τ0,
        hσself (cellOf τ0 hτ0) (hcellOf_spec τ0 hτ0).1 σi ⟨bpS ⟨p.1, hp1K⟩, by rw [← hbpE p.1 hp1K]; exact hbpEp⟩]
      exact congrArg (fun j => θ B1 j ⟨bpS ⟨q.1, hq1K⟩, hB1mem⟩)
        (hσcoh D.val D.property (cellOf τ0 hτ0) (hcellOf_spec τ0 hτ0).1 hB0sub
          (cellOf τq hτq) (hcellOf_spec τq hτq).1 hB1subB0 hB1sub i
          ⟨bpS ⟨q.1, hq1K⟩, hB1mem⟩)
    have step4 : Ffun τ0 hτ0 (cellOf τ0 hτ0) (hcellOf_spec τ0 hτ0).1 subset_closure σi q.1 =
        Fext τ0 hτ0 ⟨σi.val + 1, by have h1 := σi.isLt; omega⟩ q.1 := by
      have h := hFextMid τ0 hτ0 ⟨σi.val + 1, by have h1 := σi.isLt; omega⟩
        (by simp) (by have h1 := σi.isLt; show σi.val + 1 ≠ k (cellOf τ0 hτ0) + 1; omega) q.1
      have hidx : (⟨σi.val + 1 - 1, by have h1 := σi.isLt; omega⟩ :
          Fin (k B0)) = σi := Fin.ext (by show σi.val + 1 - 1 = σi.val; omega)
      exact (congrArg (fun j => Ffun τ0 hτ0 B0 hB0D subset_closure j q.1) hidx).symm.trans
        h.symm
    exact step1.trans (step2.trans (step3.trans step4))
  have hrangeσ : Set.range (Subtype.val : ↥σ → EuclideanSpace ℝ (Fin N0) × ℝ) =
      (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  have hp' : p ∈ intrinsicInterior ℝ (convexHull ℝ
      (Set.range (Subtype.val : ↥σ → EuclideanSpace ℝ (Fin N0) × ℝ))) := by
    rwa [hrangeσ]
  obtain ⟨w, hwpos, hwsum, hwcomb⟩ :=
    (L.indep hσ).mem_intrinsicInterior_convexHull_iff.1 hp'
  have hp1comb : p.1 = ∑ i : ↥σ, w i • (i.val).1 := by
    have h := congrArg Prod.fst hwcomb
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum] at h
    rw [← h]
    simp only [Prod.fst_sum, Prod.smul_fst]
  have hp2comb : p.2 = ∑ i : ↥σ, w i * (i.val).2 := by
    have h := congrArg Prod.snd hwcomb
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum] at h
    rw [← h]
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
  have hcomb1 : Finset.univ.affineCombination ℝ (fun i : ↥σ => (i.val).1) w = p.1 := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum, ← hp1comb]
  have haffcomb : ∀ f : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ,
      f p.1 = ∑ i : ↥σ, w i * f (i.val).1 := by
    intro f
    have h := Finset.map_affineCombination Finset.univ (fun i : ↥σ => (i.val).1) w hwsum f.toAffineMap
    rw [hcomb1, Finset.affineCombination_eq_linear_combination _ _ _ hwsum] at h
    simpa [smul_eq_mul] using h
  have hgraph_top : F1C C' hC' p.1 < F2C C' hC' p.1 →
      (Φ p).2 = F2C C' hC' p.1 → ∀ v ∈ σ, v.2 = (bC C' hC') v.1 := by
    intro hlt htop v hv
    have hab : (aC C' hC') p.1 < (bC C' hC') p.1 := by
      have hle := haffleC C' hC' p.1 hp1hull
      have hne : (aC C' hC') p.1 ≠ (bC C' hC') p.1 := by
        intro he
        exact absurd ((hcollapseC C' hC' p.1 hp1hull).1 he) (ne_of_lt hlt)
      exact lt_of_le_of_ne hle hne
    have hp2eq : p.2 = (bC C' hC') p.1 := by
      have hform : (Φ p).2 = F1C C' hC' p.1 +
          (p.2 - (aC C' hC') p.1) / ((bC C' hC') p.1 - (aC C' hC') p.1) *
            (F2C C' hC' p.1 - F1C C' hC' p.1) := by
        rw [hΦcell C' hC' p hpC']
        exact vertInterp_snd_of_ne _ _ _ _ _ (ne_of_lt hab)
      rw [hform] at htop
      have hne2 : ((bC C' hC') p.1 - (aC C' hC') p.1) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt hab)
      have hne3 : (F2C C' hC' p.1 - F1C C' hC' p.1) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt hlt)
      have ht1 : ((p.2 - (aC C' hC') p.1) / ((bC C' hC') p.1 - (aC C' hC') p.1)) *
          (F2C C' hC' p.1 - F1C C' hC' p.1) = F2C C' hC' p.1 - F1C C' hC' p.1 := by
        linarith
      have ht2 : (p.2 - (aC C' hC') p.1) / ((bC C' hC') p.1 - (aC C' hC') p.1) = 1 :=
        (mul_eq_right₀ hne3).1 ht1
      have ht3 : p.2 - (aC C' hC') p.1 = (bC C' hC') p.1 - (aC C' hC') p.1 :=
        (div_eq_one_iff_eq hne2).1 ht2
      linarith
    by_contra hne
    have hvC : v ∈ C' := hσC' (Finset.mem_coe.mpr hv)
    rw [hCeqC C' hC'] at hvC
    obtain ⟨hv1hull, hvband⟩ := TauCeti.mem_closedRegionBetween.mp hvC
    have hlt2 : v.2 < (bC C' hC') v.1 := lt_of_le_of_ne hvband.2 hne
    have hsumlt : (∑ i : ↥σ, w i * (i.val).2) <
        ∑ i : ↥σ, w i * ((bC C' hC') (i.val).1) := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨v, hv⟩, Finset.mem_univ _, ?_⟩
      · have hiC : (i.val) ∈ C' := hσC' i.property
        rw [hCeqC C' hC'] at hiC
        exact mul_le_mul_of_nonneg_left
          (TauCeti.mem_closedRegionBetween.mp hiC).2.2 (hwpos i).le
      · exact mul_lt_mul_of_pos_left hlt2 (hwpos ⟨v, hv⟩)
    rw [← hp2comb, ← haffcomb] at hsumlt
    rw [hp2eq] at hsumlt
    exact absurd hsumlt (lt_irrefl _)
  have hgraph_bot : F1C C' hC' p.1 < F2C C' hC' p.1 →
      (Φ p).2 = F1C C' hC' p.1 → ∀ v ∈ σ, v.2 = (aC C' hC') v.1 := by
    intro hlt hbot v hv
    have hab : (aC C' hC') p.1 < (bC C' hC') p.1 := by
      have hle := haffleC C' hC' p.1 hp1hull
      have hne : (aC C' hC') p.1 ≠ (bC C' hC') p.1 := by
        intro he
        exact absurd ((hcollapseC C' hC' p.1 hp1hull).1 he) (ne_of_lt hlt)
      exact lt_of_le_of_ne hle hne
    have hp2eq : p.2 = (aC C' hC') p.1 := by
      have hform : (Φ p).2 = F1C C' hC' p.1 +
          (p.2 - (aC C' hC') p.1) / ((bC C' hC') p.1 - (aC C' hC') p.1) *
            (F2C C' hC' p.1 - F1C C' hC' p.1) := by
        rw [hΦcell C' hC' p hpC']
        exact vertInterp_snd_of_ne _ _ _ _ _ (ne_of_lt hab)
      rw [hform] at hbot
      have hne2 : ((bC C' hC') p.1 - (aC C' hC') p.1) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt hab)
      have hne3 : (F2C C' hC' p.1 - F1C C' hC' p.1) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt hlt)
      have ht1 : ((p.2 - (aC C' hC') p.1) / ((bC C' hC') p.1 - (aC C' hC') p.1)) *
          (F2C C' hC' p.1 - F1C C' hC' p.1) = 0 := by linarith
      have ht2 : (p.2 - (aC C' hC') p.1) / ((bC C' hC') p.1 - (aC C' hC') p.1) = 0 :=
        (mul_eq_zero.1 ht1).resolve_right hne3
      have ht3 : p.2 - (aC C' hC') p.1 = 0 :=
        (div_eq_zero_iff.1 ht2).resolve_right hne2
      linarith
    by_contra hne
    have hvC : v ∈ C' := hσC' (Finset.mem_coe.mpr hv)
    rw [hCeqC C' hC'] at hvC
    obtain ⟨hv1hull, hvband⟩ := TauCeti.mem_closedRegionBetween.mp hvC
    have hlt2 : (aC C' hC') v.1 < v.2 := lt_of_le_of_ne hvband.1 (Ne.symm hne)
    have hsumlt : (∑ i : ↥σ, w i * ((aC C' hC') (i.val).1)) <
        ∑ i : ↥σ, w i * (i.val).2 := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨v, hv⟩, Finset.mem_univ _, ?_⟩
      · have hiC : (i.val) ∈ C' := hσC' i.property
        rw [hCeqC C' hC'] at hiC
        exact mul_le_mul_of_nonneg_left
          (TauCeti.mem_closedRegionBetween.mp hiC).2.1 (hwpos i).le
      · exact mul_lt_mul_of_pos_left hlt2 (hwpos ⟨v, hv⟩)
    rw [← hp2comb, ← haffcomb] at hsumlt
    rw [hp2eq] at hsumlt
    exact absurd hsumlt (lt_irrefl _)
  have hΦq_of_graph_top : (∀ v ∈ σ, v.2 = (bC C' hC') v.1) →
      (Φ q).2 = F2C C' hC' q.1 := by
    intro hgraph
    have hq1hull : q.1 ∈ convexHull ℝ ((sC C' hC') : Set (EuclideanSpace ℝ (Fin N0))) := by
      have hcc := hqC'
      rw [hCeqC C' hC'] at hcc
      exact (TauCeti.mem_closedRegionBetween.mp hcc).1
    have hq2eq : q.2 = (bC C' hC') q.1 := by
      obtain ⟨u, hu0, hu1, huq⟩ := Finset.mem_convexHull'.1 hq
      have hqcomb : q = ∑ v ∈ σ, u v • v := by
        rw [← huq]
      have hq1comb : q.1 = ∑ v ∈ σ, u v • v.1 := by
        rw [hqcomb]
        simp only [Prod.fst_sum, Prod.smul_fst]
      have hcomb1q : σ.affineCombination ℝ
          (fun v : EuclideanSpace ℝ (Fin N0) × ℝ => v.1) u = q.1 := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hu1]
        exact hq1comb.symm
      have h := Finset.map_affineCombination σ
        (fun v : EuclideanSpace ℝ (Fin N0) × ℝ => v.1) u hu1 ((bC C' hC').toAffineMap)
      rw [hcomb1q] at h
      have h2 : q.2 = ∑ v ∈ σ, u v * v.2 := by
        rw [hqcomb]
        simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      rw [h2]
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hu1] at h
      have h3 : (bC C' hC') q.1 = ∑ v ∈ σ, u v * ((bC C' hC') v.1) := by
        simpa [smul_eq_mul] using h
      rw [h3]
      exact Finset.sum_congr rfl (fun v hv => by rw [hgraph v hv])
    rw [hΦcell C' hC' q hqC']
    by_cases he : (aC C' hC') q.1 = (bC C' hC') q.1
    · rw [vertInterp_snd_of_eq _ _ _ _ _ he,
        (hcollapseC C' hC' q.1 hq1hull).1 he]
    · rw [vertInterp_snd_of_ne _ _ _ _ _ he, hq2eq]
      have hne2 : ((bC C' hC') q.1 - (aC C' hC') q.1) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_ne (haffleC C' hC' q.1 hq1hull)
          (fun h => he h)))
      rw [div_self hne2]
      ring
  have hΦq_of_graph_bot : (∀ v ∈ σ, v.2 = (aC C' hC') v.1) →
      (Φ q).2 = F1C C' hC' q.1 := by
    intro hgraph
    have hq1hull : q.1 ∈ convexHull ℝ ((sC C' hC') : Set (EuclideanSpace ℝ (Fin N0))) := by
      have hcc := hqC'
      rw [hCeqC C' hC'] at hcc
      exact (TauCeti.mem_closedRegionBetween.mp hcc).1
    have hq2eq : q.2 = (aC C' hC') q.1 := by
      obtain ⟨u, hu0, hu1, huq⟩ := Finset.mem_convexHull'.1 hq
      have hqcomb : q = ∑ v ∈ σ, u v • v := by
        rw [← huq]
      have hq1comb : q.1 = ∑ v ∈ σ, u v • v.1 := by
        rw [hqcomb]
        simp only [Prod.fst_sum, Prod.smul_fst]
      have hcomb1q : σ.affineCombination ℝ
          (fun v : EuclideanSpace ℝ (Fin N0) × ℝ => v.1) u = q.1 := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hu1]
        exact hq1comb.symm
      have h := Finset.map_affineCombination σ
        (fun v : EuclideanSpace ℝ (Fin N0) × ℝ => v.1) u hu1 ((aC C' hC').toAffineMap)
      rw [hcomb1q] at h
      have h2 : q.2 = ∑ v ∈ σ, u v * v.2 := by
        rw [hqcomb]
        simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      rw [h2]
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hu1] at h
      have h3 : (aC C' hC') q.1 = ∑ v ∈ σ, u v * ((aC C' hC') v.1) := by
        simpa [smul_eq_mul] using h
      rw [h3]
      exact Finset.sum_congr rfl (fun v hv => by rw [hgraph v hv])
    rw [hΦcell C' hC' q hqC']
    by_cases he : (aC C' hC') q.1 = (bC C' hC') q.1
    · rw [vertInterp_snd_of_eq _ _ _ _ _ he]
    · rw [vertInterp_snd_of_ne _ _ _ _ _ he, hq2eq]
      simp
  have hStrictp : ∀ {i j : Fin (k B0 + 2)}, i.val < j.val →
      Fext τ0 hτ0 i p.1 < Fext τ0 hτ0 j p.1 :=
    fun hij => hFextStrict τ0 hτ0 ⟨p.1, hp1K⟩ hpτ0 _ _ hij
  have hgoal : ∀ z ∈ closure E, z = Fin.cons (Φ q).2 (bpE q.1) →
      q ∈ Dom D := by
    intro z hzE hz
    subst hz
    refine (hDomiff D q).mpr ⟨hqL, ?_⟩
    have hmem : Fin.cons (Φ q).2 (bpE q.1) ∈ closure
        ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells D.val (θ D.val)) :=
      closure_mono (fun y hy => (⟨hEsub hy, Set.mem_sUnion.mpr ⟨E, hE, hy⟩⟩ :
          y ∈ (u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells D.val (θ D.val))) hzE
    exact hmem
  rcases TauCeti.mem_stackCells.mp hE with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hwpE' : Fin.cons (Φ p).2 (bpE p.1) ∈ closure
        (TauCeti.cylinder D.val '' TauCeti.sectionSet (θ D.val) s) := by
      rwa [← hs] at hwpE
    have hpeq2 : (Φ p).2 = θ B0 (σfun D.val D.property B0 hB0D hB0sub s) ⟨bpE p.1, hbpEp⟩ :=
      hClosureSection D.val D.property B0 hB0D hB0sub s _ hwpE'
        (by rw [Fin.tail_cons]; exact hbpEp)
    rw [hθp s] at hpeq2
    have hge1 : L1.val ≤ (σfun D.val D.property B0 hB0D hB0sub s).val + 1 := by
      by_contra hgt
      push_neg at hgt
      have hlt : Fext τ0 hτ0 ⟨(σfun D.val D.property B0 hB0D hB0sub s).val + 1,
            by have h1 := (σfun D.val D.property B0 hB0D hB0sub s).isLt; omega⟩ p.1 <
          Fext τ0 hτ0 L1 p.1 := hStrictp hgt
      rw [← hF1p] at hlt
      linarith [hpeq2, hΦpband.2.1, hlt]
    have hle2 : (σfun D.val D.property B0 hB0D hB0sub s).val + 1 ≤ L2.val := by
      by_contra hgt
      push_neg at hgt
      have hlt : Fext τ0 hτ0 L2 p.1 < Fext τ0 hτ0
          ⟨(σfun D.val D.property B0 hB0D hB0sub s).val + 1,
            by have h1 := (σfun D.val D.property B0 hB0D hB0sub s).isLt; omega⟩ p.1 :=
        hStrictp hgt
      rw [← hF2p] at hlt
      linarith [hpeq2, hΦpband.2.2, hlt]
    have hqeq : (Φ q).2 = θ B1 (σfun D.val D.property B1 hB1D hB1sub s) ⟨bpE q.1, hbpEq⟩ := by
      rw [hθq s]
      by_cases hLL : L1.val = L2.val
      · have hmeq : (σfun D.val D.property B0 hB0D hB0sub s).val + 1 = L1.val := by omega
        have h1 : Fext τ0 hτ0 ⟨(σfun D.val D.property B0 hB0D hB0sub s).val + 1,
              by have h1 := (σfun D.val D.property B0 hB0D hB0sub s).isLt; omega⟩ q.1 =
            Fext τ0 hτ0 L1 q.1 := congrArg (fun j => Fext τ0 hτ0 j q.1) (Fin.ext hmeq)
        have hF1F2 : F1C C' hC' q.1 = F2C C' hC' q.1 := by
          rw [hF1q, hF2q]
          congr 1
          exact Fin.ext hLL
        rw [h1, ← hF1q, hF1F2]
        exact le_antisymm hΦqband.2.2 (hF1F2.ge.trans hΦqband.2.1)
      · have hlt : F1C C' hC' p.1 < F2C C' hC' p.1 := by
          rw [hF1p, hF2p]
          exact hStrictp (by omega)
        have hmeq1 : (σfun D.val D.property B0 hB0D hB0sub s).val + 1 = L1.val ∨
            (σfun D.val D.property B0 hB0D hB0sub s).val + 1 = L2.val := by omega
        rcases hmeq1 with hmeq | hmeq
        · have hΦp2 : (Φ p).2 = F1C C' hC' p.1 := by
            rw [hpeq2, hF1p]
            congr 1
            exact Fin.ext hmeq
          have hΦq2 : (Φ q).2 = F1C C' hC' q.1 :=
            hΦq_of_graph_bot (hgraph_bot hlt hΦp2)
          rw [hΦq2, hF1q]
          congr 1
          exact Fin.ext hmeq.symm
        · have hΦp2 : (Φ p).2 = F2C C' hC' p.1 := by
            rw [hpeq2, hF2p]
            congr 1
            exact Fin.ext hmeq
          have hΦq2 : (Φ q).2 = F2C C' hC' q.1 :=
            hΦq_of_graph_top (hgraph_top hlt hΦp2)
          rw [hΦq2, hF2q]
          congr 1
          exact Fin.ext hmeq.symm
    have hwqE : Fin.cons (Φ q).2 (bpE q.1) ∈ closure
        (TauCeti.cylinder D.val '' TauCeti.sectionSet (θ D.val) s) :=
      hClosureBandSection D.val D.property B1 hB1D hB1sub s _
        (by rw [Fin.tail_cons]; exact hbpEq) hqeq
    rw [hs] at hwqE
    exact hgoal _ hwqE rfl
  · have hwpE' : Fin.cons (Φ p).2 (bpE p.1) ∈ closure
        (TauCeti.cylinder D.val '' TauCeti.sectorSet (θ D.val) s) := by
      rwa [← hs] at hwpE
    obtain ⟨hineq1, hineq2⟩ := hClosureSector D.val D.property B0 hB0D hB0sub s _
      hwpE' (by rw [Fin.tail_cons]; exact hbpEp)
    have hqineq1 : ∀ i : Fin (k D.val), i.castSucc < s →
        θ B1 (σfun D.val D.property B1 hB1D hB1sub i) ⟨bpE q.1, hbpEq⟩ ≤ (Φ q).2 := by
      intro i hi
      rw [hθq i]
      have hpi : Fext τ0 hτ0 ⟨(σfun D.val D.property B0 hB0D hB0sub i).val + 1,
            by have h1 := (σfun D.val D.property B0 hB0D hB0sub i).isLt; omega⟩ p.1 ≤
          (Φ p).2 := by
        have h2 : θ B0 (σfun D.val D.property B0 hB0D hB0sub i) ⟨bpE p.1, hbpEp⟩ ≤
            (Φ p).2 := hineq1 i hi
        rwa [hθp i] at h2
      have hm2 : (σfun D.val D.property B0 hB0D hB0sub i).val + 1 ≤ L2.val := by
        by_contra hgt
        push_neg at hgt
        have hlt : Fext τ0 hτ0 L2 p.1 < Fext τ0 hτ0
            ⟨(σfun D.val D.property B0 hB0D hB0sub i).val + 1,
              by have h1 := (σfun D.val D.property B0 hB0D hB0sub i).isLt; omega⟩ p.1 :=
          hStrictp hgt
        rw [← hF2p] at hlt
        linarith [hpi, hΦpband.2.2, hlt]
      by_cases hm1 : (σfun D.val D.property B0 hB0D hB0sub i).val + 1 ≤ L1.val
      · refine (hFextMono τ0 hτ0 _ _ hm1 q.1 hq1τ0).trans ?_
        rw [← hF1q]
        exact hΦqband.2.1
      · have hm1' : L1.val < (σfun D.val D.property B0 hB0D hB0sub i).val + 1 :=
          Nat.lt_of_not_ge hm1
        have hmeq : (σfun D.val D.property B0 hB0D hB0sub i).val + 1 = L2.val := by
          omega
        have hΦp2 : (Φ p).2 = F2C C' hC' p.1 := by
          have h1 : Fext τ0 hτ0 ⟨(σfun D.val D.property B0 hB0D hB0sub i).val + 1,
                by have h1 := (σfun D.val D.property B0 hB0D hB0sub i).isLt; omega⟩ p.1 =
              F2C C' hC' p.1 := by
            rw [hF2p]
            congr 1
            exact Fin.ext hmeq
          exact le_antisymm hΦpband.2.2 (h1.ge.trans hpi)
        have hlt : F1C C' hC' p.1 < F2C C' hC' p.1 := by
          rw [hF1p, hF2p]
          exact hStrictp (by omega)
        have hΦq2 : (Φ q).2 = F2C C' hC' q.1 :=
          hΦq_of_graph_top (hgraph_top hlt hΦp2)
        rw [hΦq2, hF2q]
        exact (congrArg (fun j => Fext τ0 hτ0 j q.1) (Fin.ext hmeq)).le
    have hqineq2 : ∀ i : Fin (k D.val), s ≤ i.castSucc →
        (Φ q).2 ≤ θ B1 (σfun D.val D.property B1 hB1D hB1sub i) ⟨bpE q.1, hbpEq⟩ := by
      intro i hi
      rw [hθq i]
      have hpi : (Φ p).2 ≤ Fext τ0 hτ0 ⟨(σfun D.val D.property B0 hB0D hB0sub i).val + 1,
            by have h1 := (σfun D.val D.property B0 hB0D hB0sub i).isLt; omega⟩ p.1 := by
        have h2 : (Φ p).2 ≤ θ B0 (σfun D.val D.property B0 hB0D hB0sub i) ⟨bpE p.1, hbpEp⟩ :=
          hineq2 i hi
        rwa [hθp i] at h2
      have hm1 : L1.val ≤ (σfun D.val D.property B0 hB0D hB0sub i).val + 1 := by
        by_contra hgt
        push_neg at hgt
        have hlt : Fext τ0 hτ0 ⟨(σfun D.val D.property B0 hB0D hB0sub i).val + 1,
              by have h1 := (σfun D.val D.property B0 hB0D hB0sub i).isLt; omega⟩ p.1 <
            Fext τ0 hτ0 L1 p.1 :=
          hStrictp hgt
        rw [← hF1p] at hlt
        linarith [hpi, hΦpband.2.1, hlt]
      by_cases hm2 : L2.val ≤ (σfun D.val D.property B0 hB0D hB0sub i).val + 1
      · refine (le_trans ?_) (hFextMono τ0 hτ0 _ _ hm2 q.1 hq1τ0)
        rw [← hF2q]
        exact hΦqband.2.2
      · have hm2' : (σfun D.val D.property B0 hB0D hB0sub i).val + 1 < L2.val :=
          Nat.lt_of_not_ge hm2
        have hmeq : (σfun D.val D.property B0 hB0D hB0sub i).val + 1 = L1.val := by
          omega
        have hΦp2 : (Φ p).2 = F1C C' hC' p.1 := by
          have h1 : Fext τ0 hτ0 ⟨(σfun D.val D.property B0 hB0D hB0sub i).val + 1,
                by have h1 := (σfun D.val D.property B0 hB0D hB0sub i).isLt; omega⟩ p.1 =
              F1C C' hC' p.1 := by
            rw [hF1p]
            congr 1
            exact Fin.ext hmeq
          exact le_antisymm (hpi.trans h1.le) hΦpband.2.1
        have hlt : F1C C' hC' p.1 < F2C C' hC' p.1 := by
          rw [hF1p, hF2p]
          exact hStrictp (by omega)
        have hΦq2 : (Φ q).2 = F1C C' hC' q.1 :=
          hΦq_of_graph_bot (hgraph_bot hlt hΦp2)
        rw [hΦq2, hF1q]
        exact (congrArg (fun j => Fext τ0 hτ0 j q.1) (Fin.ext hmeq)).ge
    have hwqE : Fin.cons (Φ q).2 (bpE q.1) ∈ closure
        (TauCeti.cylinder D.val '' TauCeti.sectorSet (θ D.val) s) :=
      hClosureBandSector D.val D.property B1 hB1D hB1sub s _
        (by rw [Fin.tail_cons]; exact hbpEq) hqineq1 hqineq2
    rw [hs] at hwqE
    exact hgoal _ hwqE rfl
-- All interior points of a face lie in one stack cell over the carrier cell.

end HodgeAtoms
