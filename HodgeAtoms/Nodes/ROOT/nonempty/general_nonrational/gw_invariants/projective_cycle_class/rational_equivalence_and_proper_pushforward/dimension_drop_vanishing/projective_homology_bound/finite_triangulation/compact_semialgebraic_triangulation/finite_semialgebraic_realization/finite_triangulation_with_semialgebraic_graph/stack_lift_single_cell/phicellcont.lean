module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
public import TauCeti.Analysis.Convex.RegionBetween
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.Analysis.Convex.Function.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.vertinterp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.vertinterp.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftPhiCellCont {n N0 : ℕ} {C0 M : ℝ}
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
    {Fext : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
        Fin (k (cellOf τ hτ) + 2) → EuclideanSpace ℝ (Fin N0) → ℝ}
    {Aext : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
        Fin (k (cellOf τ hτ) + 2) → (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)}
    {aff : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟), cellOf τ hτ ⊆ closure D → Fin (k D) →
        (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)}
    {bpS : K0.space → (Fin n → ℝ)}
    {sC : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → Finset (EuclideanSpace ℝ (Fin N0))}
    {F1C F2C : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → EuclideanSpace ℝ (Fin N0) → ℝ}
    {aC bC : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)}
    {Φ Ψ : EuclideanSpace ℝ (Fin N0) × ℝ → EuclideanSpace ℝ (Fin N0) × ℝ}
    (hL0space : L0.space = K0.space)
    (hstack : BoundaryMatchingSemialgebraicStacks 𝒟 k θ)
    (hcellOf_spec : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      cellOf τ hτ ∈ 𝒟 ∧ ∀ x : K0.space,
        x.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
          bpS x ∈ cellOf τ hτ)
    (hsC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam), sC C hC ∈ L0.faces)
    (hCeqC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      C = TauCeti.closedRegionBetween (⇑(aC C hC)) (⇑(bC C hC))
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (hF1contC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      ContinuousOn (F1C C hC) (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (hF2contC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      ContinuousOn (F2C C hC) (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (hFleC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) → F1C C hC x ≤ F2C C hC x)
    (haffleC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) →
        (aC C hC) x ≤ (bC C hC) x)
    (hcollapseC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) →
        ((aC C hC) x = (bC C hC) x ↔ F1C C hC x = F2C C hC x))
    (haff : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D)),
      Set.EqOn (⇑(aff t ht D hD hBD i)) (Ffun t ht D hD hBD i)
        (t : Set (EuclideanSpace ℝ (Fin N0))))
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
    (hσself : ∀ (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟) (j : Fin (k B)) (x : B),
      σfun B hB B hB subset_closure j = j)
    (hM : ∀ (t : Finset (EuclideanSpace ℝ (Fin N0))) (ht : t ∈ L0.faces)
      (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf t ht ⊆ closure D) (i : Fin (k D))
      (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N0))) →
        |Ffun t ht D hD hBD i x| ≤ M)
    (hC0pos : 1 ≤ C0)
    (hC0gt : M < C0)
    (hcarrier : ∀ {τ s : Finset (EuclideanSpace ℝ (Fin N0))} {x : EuclideanSpace ℝ (Fin N0)},
      τ ∈ L0.faces → s ∈ L0.faces →
      x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0))) → τ ⊆ s)
    (hFext0 : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = 0) (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ i x = -C0)
    (hFextTop : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = k (cellOf τ hτ) + 1)
      (x : EuclideanSpace ℝ (Fin N0)), Fext τ hτ i x = C0)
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
    (hAextStrict : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (x : EuclideanSpace ℝ (Fin N0))
        (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
        (i j : Fin (k (cellOf τ hτ) + 2)), i < j → Aext τ hτ i x < Aext τ hτ j x)
    (hFextStrict : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (y : K0.space)
        (hy : y.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
        (i j : Fin (k (cellOf τ hτ) + 2)), i < j → Fext τ hτ i y.val < Fext τ hτ j y.val)
    (hbracket : ∀ (m : ℕ) (V : Fin (m + 2) → ℝ),
      (∀ i j : Fin (m + 2), i < j → V i < V j) →
      V ⟨0, by omega⟩ = -C0 → V ⟨m + 1, by omega⟩ = C0 →
      ∀ t ∈ Set.Icc (-C0) C0, ∃ l : Fin (m + 1),
        V ⟨l.val, by have h1 := l.isLt; omega⟩ ≤ t ∧
          t ≤ V ⟨l.val + 1, by have h1 := l.isLt; omega⟩)
    (hPLuniqGen : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (x : EuclideanSpace ℝ (Fin N0))
      (F G : Fin (k (cellOf τ hτ) + 2) → EuclideanSpace ℝ (Fin N0) → ℝ)
      (hGstrict : ∀ i j : Fin (k (cellOf τ hτ) + 2), i < j → G i x < G j x)
      (t : ℝ) (l1 l2 l3 l4 : Fin (k (cellOf τ hτ) + 2))
      (hl12 : l1.val ≤ l2.val ∧ l2.val ≤ l1.val + 1)
      (hl34 : l3.val ≤ l4.val ∧ l4.val ≤ l3.val + 1)
      (ht1 : t ∈ Set.Icc (G l1 x) (G l2 x))
      (ht2 : t ∈ Set.Icc (G l3 x) (G l4 x)),
      vertInterp (F l1) (F l2) (G l1) (G l2) (x, t) =
        vertInterp (F l3) (F l4) (G l3) (G l4) (x, t))
    (hboundCell : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) →
      (⇑(aC C hC)) x ∈ Set.Icc (-C0) C0 ∧ (⇑(bC C hC)) x ∈ Set.Icc (-C0) C0 ∧
      F1C C hC x ∈ Set.Icc (-C0) C0 ∧ F2C C hC x ∈ Set.Icc (-C0) C0)
    (hΦformula : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 →
      ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (l : Fin (k (cellOf τ hτ) + 1)),
      p.1 ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
      Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ p.1 ≤ p.2 →
      p.2 ≤ Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ p.1 →
      Φ p = vertInterp (Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
        (Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)
        (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
        (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩)) p)
    (hΨformula : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p.1 ∈ L0.space → p.2 ∈ Set.Icc (-C0) C0 →
      ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (l : Fin (k (cellOf τ hτ) + 1)),
      p.1 ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
      Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩ p.1 ≤ p.2 →
      p.2 ≤ Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ p.1 →
      Ψ p = vertInterp (⇑(Aext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩))
        (⇑(Aext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩))
        (Fext τ hτ ⟨l.val, by have h1 := l.isLt; omega⟩)
        (Fext τ hτ ⟨l.val + 1, by have h1 := l.isLt; omega⟩) p)
    (hCanonCell : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ sC C hC),
      ∃ L1 L2 : Fin (k (cellOf τ hτ) + 2),
        L1.val ≤ L2.val ∧ L2.val ≤ L1.val + 1 ∧
        Set.EqOn (F1C C hC) (Fext τ hτ L1) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (F2C C hC) (Fext τ hτ L2) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (⇑(aC C hC)) (⇑(Aext τ hτ L1)) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (⇑(bC C hC)) (⇑(Aext τ hτ L2)) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))) :
    ((∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p ∈ C → Φ p = vertInterp (F1C C hC) (F2C C hC) (⇑(aC C hC)) (⇑(bC C hC)) p) ∧
      (∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      q ∈ TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))) →
      Ψ q = vertInterp (⇑(aC C hC)) (⇑(bC C hC)) (F1C C hC) (F2C C hC) q) ∧
      (∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p ∈ C → Φ p ∈ TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))))) ∧
      (∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      q ∈ TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))) →
      Ψ q ∈ C) ∧
      (∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam), ContinuousOn Φ C) ∧
      (∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      ContinuousOn Ψ (TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))) ∧
      (∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (v : EuclideanSpace ℝ (Fin N0)) (hvτ : v ∈ τ) (hv : v ∈ K0.space)
      (hvB : bpS ⟨v, hv⟩ ∈ cellOf τ hτ)
      (i j : Fin (k (cellOf τ hτ) + 2)), i.val < j.val → Aext τ hτ i v < Aext τ hτ j v)) := by
  have hΦcell : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p ∈ C → Φ p = vertInterp (F1C C hC) (F2C C hC) (⇑(aC C hC)) (⇑(bC C hC)) p := by
    intro C hC p hpC
    rw [hCeqC C hC] at hpC
    obtain ⟨hp1hull, hp2band⟩ := TauCeti.mem_closedRegionBetween.mp hpC
    have hp1 : p.1 ∈ L0.space := L0.convexHull_subset_space (hsC C hC) hp1hull
    have hbound := hboundCell C hC p.1 hp1hull
    have hp2 : p.2 ∈ Set.Icc (-C0) C0 := ⟨hbound.1.1.trans hp2band.1, hp2band.2.trans hbound.2.1.2⟩
    obtain ⟨τ, hτhx, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hp1
    obtain ⟨hτ, hxτ⟩ := hτhx
    have hτs : τ ⊆ sC C hC := hcarrier hτ (hsC C hC) hxτ hp1hull
    obtain ⟨l, hl1, hl2⟩ := hbracket (k (cellOf τ hτ)) (fun i => Aext τ hτ i p.1)
      (fun i j hij => hAextStrict τ hτ p.1 hxτ i j hij)
      (hAext0 τ hτ ⟨0, by omega⟩ rfl p.1)
      (hAextTop τ hτ ⟨k (cellOf τ hτ) + 1, by omega⟩ rfl p.1) p.2 hp2
    obtain ⟨L1, L2, hL12a, hL12b, hF1hull, hF2hull, haEqOn, hbEqOn⟩ :=
      hCanonCell C hC τ hτ hτs
    have hF1eq := hF1hull (intrinsicInterior_subset hxτ)
    have hF2eq := hF2hull (intrinsicInterior_subset hxτ)
    have haeq := haEqOn (intrinsicInterior_subset hxτ)
    have hbeq := hbEqOn (intrinsicInterior_subset hxτ)
    rw [hΦformula p hp1 hp2 τ hτ l hxτ hl1 hl2]
    have huniq := hPLuniqGen τ hτ p.1 (Fext τ hτ) (fun i => ⇑(Aext τ hτ i))
      (fun i j hij => hAextStrict τ hτ p.1 hxτ i j hij) p.2
      ⟨l.val, by have h1 := l.isLt; omega⟩ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ L1 L2
      ⟨Nat.le_succ _, le_refl _⟩ ⟨hL12a, hL12b⟩ ⟨hl1, hl2⟩
      ⟨by rw [← haeq]; exact hp2band.1, by rw [← hbeq]; exact hp2band.2⟩
    exact huniq.trans (vertInterp_congr p hF1eq.symm hF2eq.symm haeq.symm hbeq.symm)
  -- On the true band of a rectilinear cell, `Ψ` is the inverse vertInterp.
  have hΨcell : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      q ∈ TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))) →
      Ψ q = vertInterp (⇑(aC C hC)) (⇑(bC C hC)) (F1C C hC) (F2C C hC) q := by
    intro C hC q hqC
    obtain ⟨hq1hull, hq2band⟩ := TauCeti.mem_closedRegionBetween.mp hqC
    have hq1 : q.1 ∈ L0.space := L0.convexHull_subset_space (hsC C hC) hq1hull
    have hq1K : q.1 ∈ K0.space := by rwa [hL0space] at hq1
    have hbound := hboundCell C hC q.1 hq1hull
    have hq2 : q.2 ∈ Set.Icc (-C0) C0 := ⟨hbound.2.2.1.1.trans hq2band.1, hq2band.2.trans hbound.2.2.2.2⟩
    obtain ⟨τ, hτhx, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hq1
    obtain ⟨hτ, hxτ⟩ := hτhx
    have hτs : τ ⊆ sC C hC := hcarrier hτ (hsC C hC) hxτ hq1hull
    obtain ⟨l, hl1, hl2⟩ := hbracket (k (cellOf τ hτ)) (fun i => Fext τ hτ i q.1)
      (fun i j hij => hFextStrict τ hτ ⟨q.1, hq1K⟩ hxτ i j hij)
      (hFext0 τ hτ ⟨0, by omega⟩ rfl q.1)
      (hFextTop τ hτ ⟨k (cellOf τ hτ) + 1, by omega⟩ rfl q.1) q.2 hq2
    obtain ⟨L1, L2, hL12a, hL12b, hF1hull, hF2hull, haEqOn, hbEqOn⟩ :=
      hCanonCell C hC τ hτ hτs
    have hF1eq := hF1hull (intrinsicInterior_subset hxτ)
    have hF2eq := hF2hull (intrinsicInterior_subset hxτ)
    have haeq := haEqOn (intrinsicInterior_subset hxτ)
    have hbeq := hbEqOn (intrinsicInterior_subset hxτ)
    rw [hΨformula q hq1 hq2 τ hτ l hxτ hl1 hl2]
    have huniq := hPLuniqGen τ hτ q.1 (fun i => ⇑(Aext τ hτ i)) (Fext τ hτ)
      (fun i j hij => hFextStrict τ hτ ⟨q.1, hq1K⟩ hxτ i j hij) q.2
      ⟨l.val, by have h1 := l.isLt; omega⟩ ⟨l.val + 1, by have h1 := l.isLt; omega⟩ L1 L2
      ⟨Nat.le_succ _, le_refl _⟩ ⟨hL12a, hL12b⟩ ⟨hl1, hl2⟩
      ⟨by rw [← hF1eq]; exact hq2band.1, by rw [← hF2eq]; exact hq2band.2⟩
    exact huniq.trans (vertInterp_congr q haeq.symm hbeq.symm hF1eq.symm hF2eq.symm)
  have hΦmemTC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p ∈ C → Φ p ∈ TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))) := by
    intro C hC p hpC
    rw [hΦcell C hC p hpC]
    refine vertInterp_mem_closedRegionBetween (hFleC C hC) (hcollapseC C hC) ?_
    rwa [hCeqC C hC] at hpC
  have hΨmemC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      q ∈ TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))) →
      Ψ q ∈ C := by
    intro C hC q hqC
    have hmem : Ψ q ∈ TauCeti.closedRegionBetween (⇑(aC C hC)) (⇑(bC C hC))
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))) := by
      rw [hΨcell C hC q hqC]
      refine vertInterp_mem_closedRegionBetween (haffleC C hC)
        (fun x hx => (hcollapseC C hC x hx).symm) hqC
    rw [hCeqC C hC]
    exact hmem
  have hΦcontC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam), ContinuousOn Φ C := by
    intro C hC
    have hcont : ContinuousOn (vertInterp (F1C C hC) (F2C C hC) (⇑(aC C hC)) (⇑(bC C hC)))
        (TauCeti.closedRegionBetween (⇑(aC C hC)) (⇑(bC C hC))
          (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))))) :=
      continuousOn_vertInterp (hF1contC C hC) (hF2contC C hC)
        (aC C hC).continuous.continuousOn (bC C hC).continuous.continuousOn
        (hFleC C hC) (hcollapseC C hC)
    rw [hCeqC C hC]
    refine hcont.congr (fun p hp => ?_)
    have hpC : p ∈ C := by
      rw [hCeqC C hC]
      exact hp
    exact hΦcell C hC p hpC
  have hΨcontTC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      ContinuousOn Ψ (TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))))) := by
    intro C hC
    have hcont : ContinuousOn (vertInterp (⇑(aC C hC)) (⇑(bC C hC)) (F1C C hC) (F2C C hC))
        (TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
          (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))))) :=
      continuousOn_vertInterp (aC C hC).continuous.continuousOn (bC C hC).continuous.continuousOn
        (hF1contC C hC) (hF2contC C hC) (haffleC C hC)
        (fun x hx => (hcollapseC C hC x hx).symm)
    refine hcont.congr (fun q hq => ?_)
    exact hΨcell C hC q hq
  -- Canonical affine heights are strictly ordered at a vertex over its own cell.
  have hAextStrictAtVertex : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (v : EuclideanSpace ℝ (Fin N0)) (hvτ : v ∈ τ) (hv : v ∈ K0.space)
      (hvB : bpS ⟨v, hv⟩ ∈ cellOf τ hτ)
      (i j : Fin (k (cellOf τ hτ) + 2)), i.val < j.val → Aext τ hτ i v < Aext τ hτ j v := by
    intro τ hτ v hvτ hv hvB i j hij
    have hvval : ∀ (q : Fin (k (cellOf τ hτ))),
        aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure q v =
          θ (cellOf τ hτ) q ⟨bpS ⟨v, hv⟩, hvB⟩ := by
      intro q
      rw [haff τ hτ _ _ _ _ (Finset.mem_coe.mpr hvτ),
        hFvalτ τ hτ τ hτ (Finset.Subset.refl τ) (cellOf τ hτ) (hcellOf_spec τ hτ).1
          subset_closure q ⟨v, hv⟩ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvτ)) hvB,
        hσself (cellOf τ hτ) (hcellOf_spec τ hτ).1 q ⟨bpS ⟨v, hv⟩, hvB⟩]
    have hvbnd : ∀ (q : Fin (k (cellOf τ hτ))),
        |aff τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure q v| ≤ M := by
      intro q
      rw [haff τ hτ _ _ _ _ (Finset.mem_coe.mpr hvτ)]
      exact hM τ hτ _ _ _ q v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvτ))
    by_cases hi0 : i.val = 0
    · rw [hAext0 τ hτ i hi0 v]
      by_cases hjtop : j.val = k (cellOf τ hτ) + 1
      · rw [hAextTop τ hτ j hjtop v]
        linarith [hC0pos]
      · have hj0 : j.val ≠ 0 := by omega
        rw [hAextMid τ hτ j hj0 hjtop v]
        have hb := hvbnd (⟨j.val - 1, by have h1 := j.isLt; omega⟩ : Fin (k (cellOf τ hτ)))
        linarith [(abs_le.mp hb).1, hC0gt]
    · by_cases hjtop : j.val = k (cellOf τ hτ) + 1
      · have hitop : i.val ≠ k (cellOf τ hτ) + 1 := by omega
        rw [hAextTop τ hτ j hjtop v, hAextMid τ hτ i hi0 hitop v]
        have hb := hvbnd (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ)))
        linarith [(abs_le.mp hb).2, hC0gt]
      · have hitop : i.val ≠ k (cellOf τ hτ) + 1 := by omega
        have hj0 : j.val ≠ 0 := by omega
        rw [hAextMid τ hτ i hi0 hitop v, hAextMid τ hτ j hj0 hjtop v,
          hvval ⟨i.val - 1, by have h1 := i.isLt; omega⟩,
          hvval ⟨j.val - 1, by have h1 := j.isLt; omega⟩]
        refine ((hstack.stack (cellOf τ hτ) (hcellOf_spec τ hτ).1).strictMono
          ⟨bpS ⟨v, hv⟩, hvB⟩) ?_
        show i.val - 1 < j.val - 1
        omega
  -- The canonical affine sections belong to the section family.
  exact ⟨hΦcell, hΨcell, hΦmemTC, hΨmemC, hΦcontC, hΨcontTC, hAextStrictAtVertex⟩

end HodgeAtoms
