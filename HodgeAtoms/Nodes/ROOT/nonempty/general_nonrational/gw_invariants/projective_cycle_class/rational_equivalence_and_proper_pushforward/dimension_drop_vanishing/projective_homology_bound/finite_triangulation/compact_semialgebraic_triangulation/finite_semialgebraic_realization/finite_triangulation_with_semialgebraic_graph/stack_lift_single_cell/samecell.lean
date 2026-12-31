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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.carrier

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftSameCell {n N0 : ℕ} {C0 : ℝ}
    {𝒟 : Set (Set (Fin n → ℝ))} {k : Set (Fin n → ℝ) → ℕ}
    {θ : ∀ D : Set (Fin n → ℝ), Fin (k D) → D → ℝ}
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
          Fext τ hτ i x ≤ Fext τ hτ j x) :
    ∀ (σ : Finset (EuclideanSpace ℝ (Fin N0) × ℝ)) (hσ : σ ∈ L.faces)
      (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) →
      ∃ (B0 : Set (Fin n → ℝ)) (hB0 : B0 ∈ 𝒟) (E1 : Set (Fin (n + 1) → ℝ)),
        E1 ∈ TauCeti.stackCells B0 (θ B0) ∧
        ∀ q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))),
          Fin.cons (Φ q).2 (bpE q.1) ∈ E1 := by
  intro σ hσ p hp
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
  have hpL : p ∈ L.space := L.convexHull_subset_space hσ (intrinsicInterior_subset hp)
  obtain ⟨hp1L0, hp2box⟩ := hBoxOfL p hpL
  have hp1hull : p.1 ∈ convexHull ℝ ((sC C' hC') : Set (EuclideanSpace ℝ (Fin N0))) := by
    have hcc := hpC'
    rw [hCeqC C' hC'] at hcc
    exact (TauCeti.mem_closedRegionBetween.mp hcc).1
  obtain ⟨τ0, hτ0, hτ0s, hpτ0⟩ :=
    Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior
      (hsC C' hC') hp1hull
  set B0 := cellOf τ0 hτ0 with hB0def
  have hB0k : k B0 = k (cellOf τ0 hτ0) := rfl
  have hB0D : B0 ∈ 𝒟 := (hcellOf_spec τ0 hτ0).1
  have hp1K : p.1 ∈ K0.space := by rw [← hL0space]; exact hp1L0
  have hbpEp : bpE p.1 ∈ B0 := by
    rw [hbpE p.1 hp1K]
    exact (hcellOf_spec τ0 hτ0).2 ⟨p.1, hp1K⟩ hpτ0
  have hΦp1 : (Φ p).1 = p.1 := hΦfst p hp1L0 hp2box
  have hΦpband := hΦmemTC C' hC' p hpC'
  rw [TauCeti.mem_closedRegionBetween] at hΦpband
  rw [hΦp1] at hΦpband
  obtain ⟨L1, L2, hLle, hL2le, hF1eq0, hF2eq0, -, -⟩ := hCanonCell C' hC' τ0 hτ0 hτ0s
  have hp1τ0hull : p.1 ∈ convexHull ℝ ((τ0 : Set (EuclideanSpace ℝ (Fin N0)))) :=
    intrinsicInterior_subset hpτ0
  have hF1p : F1C C' hC' p.1 = Fext τ0 hτ0 L1 p.1 := hF1eq0 hp1τ0hull
  have hF2p : F2C C' hC' p.1 = Fext τ0 hτ0 L2 p.1 := hF2eq0 hp1τ0hull
  have hcar : ∀ q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))),
      q.1 ∈ intrinsicInterior ℝ (convexHull ℝ ((τ0 : Set (EuclideanSpace ℝ (Fin N0))))) ∧
      q.1 ∈ convexHull ℝ ((τ0 : Set (EuclideanSpace ℝ (Fin N0)))) ∧
      bpE q.1 ∈ B0 ∧ (Φ q).1 = q.1 ∧ q ∈ L.space := by
    intro q hq
    have hqL : q ∈ L.space := L.convexHull_subset_space hσ (intrinsicInterior_subset hq)
    obtain ⟨hq1L0, hq2box⟩ := hBoxOfL q hqL
    have hq1τ0 : q.1 ∈ convexHull ℝ ((τ0 : Set (EuclideanSpace ℝ (Fin N0)))) :=
      hCarrierMono σ hσ p q hp (intrinsicInterior_subset hq) C' hC' hσC' τ0 hτ0 hτ0s hpτ0
    obtain ⟨τq, hτq, hτqτ0, hqτq⟩ :=
      Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hτ0 hq1τ0
    have hp1τq : p.1 ∈ convexHull ℝ ((τq : Set (EuclideanSpace ℝ (Fin N0)))) :=
      hCarrierMono σ hσ q p hq (intrinsicInterior_subset hp) C' hC' hσC' τq hτq
        (hτqτ0.trans hτ0s) hqτq
    obtain ⟨τ'', hτ'', hτ''τq, hpτ''⟩ :=
      Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hτq hp1τq
    obtain ⟨τv, -, huniq⟩ :=
      Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hp1L0
    have hτ0sub : τ0 ⊆ τq := by
      have h1 : τ'' = τv := huniq τ'' ⟨hτ'', hpτ''⟩
      have h2 : τ0 = τv := huniq τ0 ⟨hτ0, hpτ0⟩
      rw [h2, ← h1]
      exact hτ''τq
    have hτqeq : τq = τ0 := Finset.Subset.antisymm hτqτ0 hτ0sub
    have hτqeq' : τ0 = τq := hτqeq.symm
    subst hτqeq'
    have hq1K : q.1 ∈ K0.space := by rw [← hL0space]; exact hq1L0
    refine ⟨hqτq, intrinsicInterior_subset hqτq, ?_, hΦfst q hq1L0 hq2box, hqL⟩
    rw [hbpE q.1 hq1K]
    exact (hcellOf_spec τ0 hτ0).2 ⟨q.1, hq1K⟩ hqτq
  have hθ0 : ∀ (j : Fin (k B0)) (q : EuclideanSpace ℝ (Fin N0) × ℝ)
      (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))))
      (hb : bpE q.1 ∈ B0),
      θ B0 j ⟨bpE q.1, hb⟩ =
        Fext τ0 hτ0 ⟨j.val + 1, by have h1 := j.isLt; omega⟩ q.1 := by
    intro j q hq hb
    obtain ⟨hqτ0, -, -, -, hqL⟩ := hcar q hq
    have hq1K : q.1 ∈ K0.space := by rw [← hL0space]; exact (hBoxOfL q hqL).1
    have hmid : Fext τ0 hτ0 ⟨j.val + 1, by have h1 := j.isLt; omega⟩ q.1 =
        Ffun τ0 hτ0 B0 hB0D subset_closure j q.1 := by
      have h := hFextMid τ0 hτ0 ⟨j.val + 1, by have h1 := j.isLt; omega⟩
        (by simp) (by have h1 := j.isLt; show j.val + 1 ≠ k (cellOf τ0 hτ0) + 1; omega) q.1
      have hidx : (⟨j.val + 1 - 1, by have h1 := j.isLt; omega⟩ : Fin (k B0)) = j :=
        Fin.ext (by show j.val + 1 - 1 = j.val; omega)
      exact h.trans (congrArg (fun j' => Ffun τ0 hτ0 B0 hB0D subset_closure j' q.1) hidx)
    have step2 : Ffun τ0 hτ0 B0 hB0D subset_closure j q.1 = θ B0 j ⟨bpE q.1, hb⟩ := by
      rw [hFint τ0 hτ0 B0 hB0D subset_closure j ⟨q.1, hq1K⟩ hqτ0,
        hσself B0 hB0D j ⟨bpS ⟨q.1, hq1K⟩, (hcellOf_spec τ0 hτ0).2 ⟨q.1, hq1K⟩ hqτ0⟩]
      exact congrArg (θ B0 j) (Subtype.ext (hbpE q.1 hq1K).symm)
    exact (hmid.trans step2).symm
  have hrangeσ : Set.range (Subtype.val : ↥σ → EuclideanSpace ℝ (Fin N0) × ℝ) =
      (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  have hgraph_top_gen : ∀ r ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))),
      F1C C' hC' r.1 < F2C C' hC' r.1 → (Φ r).2 = F2C C' hC' r.1 →
      ∀ v ∈ σ, v.2 = (bC C' hC') v.1 := by
    intro r hr hlt htop v hv
    have hrC' : r ∈ C' := hhullC' (intrinsicInterior_subset hr)
    have hr1hull : r.1 ∈ convexHull ℝ ((sC C' hC') : Set (EuclideanSpace ℝ (Fin N0))) := by
      have hcc := hrC'
      rw [hCeqC C' hC'] at hcc
      exact (TauCeti.mem_closedRegionBetween.mp hcc).1
    have hr' : r ∈ intrinsicInterior ℝ (convexHull ℝ
        (Set.range (Subtype.val : ↥σ → EuclideanSpace ℝ (Fin N0) × ℝ))) := by
      rwa [hrangeσ]
    obtain ⟨w, hwpos, hwsum, hwcomb⟩ :=
      (L.indep hσ).mem_intrinsicInterior_convexHull_iff.1 hr'
    have hr1comb : r.1 = ∑ i : ↥σ, w i • (i.val).1 := by
      have h := congrArg Prod.fst hwcomb
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum] at h
      rw [← h]
      simp only [Prod.fst_sum, Prod.smul_fst]
    have hr2comb : r.2 = ∑ i : ↥σ, w i * (i.val).2 := by
      have h := congrArg Prod.snd hwcomb
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum] at h
      rw [← h]
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
    have hcomb1 : Finset.univ.affineCombination ℝ (fun i : ↥σ => (i.val).1) w = r.1 := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum, ← hr1comb]
    have haffcomb : ∀ f : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ,
        f r.1 = ∑ i : ↥σ, w i * f (i.val).1 := by
      intro f
      have h := Finset.map_affineCombination Finset.univ (fun i : ↥σ => (i.val).1) w hwsum f.toAffineMap
      rw [hcomb1, Finset.affineCombination_eq_linear_combination _ _ _ hwsum] at h
      simpa [smul_eq_mul] using h
    have hab : (aC C' hC') r.1 < (bC C' hC') r.1 := by
      have hle := haffleC C' hC' r.1 hr1hull
      have hne : (aC C' hC') r.1 ≠ (bC C' hC') r.1 := by
        intro he
        exact absurd ((hcollapseC C' hC' r.1 hr1hull).1 he) (ne_of_lt hlt)
      exact lt_of_le_of_ne hle hne
    have hr2eq : r.2 = (bC C' hC') r.1 := by
      have hform : (Φ r).2 = F1C C' hC' r.1 +
          (r.2 - (aC C' hC') r.1) / ((bC C' hC') r.1 - (aC C' hC') r.1) *
            (F2C C' hC' r.1 - F1C C' hC' r.1) := by
        rw [hΦcell C' hC' r hrC']
        exact vertInterp_snd_of_ne _ _ _ _ _ (ne_of_lt hab)
      rw [hform] at htop
      have hne2 : ((bC C' hC') r.1 - (aC C' hC') r.1) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt hab)
      have hne3 : (F2C C' hC' r.1 - F1C C' hC' r.1) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt hlt)
      have ht1 : ((r.2 - (aC C' hC') r.1) / ((bC C' hC') r.1 - (aC C' hC') r.1)) *
          (F2C C' hC' r.1 - F1C C' hC' r.1) = F2C C' hC' r.1 - F1C C' hC' r.1 := by
        linarith
      have ht2 : (r.2 - (aC C' hC') r.1) / ((bC C' hC') r.1 - (aC C' hC') r.1) = 1 :=
        (mul_eq_right₀ hne3).1 ht1
      have ht3 : r.2 - (aC C' hC') r.1 = (bC C' hC') r.1 - (aC C' hC') r.1 :=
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
    rw [← hr2comb, ← haffcomb] at hsumlt
    rw [hr2eq] at hsumlt
    exact absurd hsumlt (lt_irrefl _)
  have hgraph_bot_gen : ∀ r ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))),
      F1C C' hC' r.1 < F2C C' hC' r.1 → (Φ r).2 = F1C C' hC' r.1 →
      ∀ v ∈ σ, v.2 = (aC C' hC') v.1 := by
    intro r hr hlt hbot v hv
    have hrC' : r ∈ C' := hhullC' (intrinsicInterior_subset hr)
    have hr1hull : r.1 ∈ convexHull ℝ ((sC C' hC') : Set (EuclideanSpace ℝ (Fin N0))) := by
      have hcc := hrC'
      rw [hCeqC C' hC'] at hcc
      exact (TauCeti.mem_closedRegionBetween.mp hcc).1
    have hr' : r ∈ intrinsicInterior ℝ (convexHull ℝ
        (Set.range (Subtype.val : ↥σ → EuclideanSpace ℝ (Fin N0) × ℝ))) := by
      rwa [hrangeσ]
    obtain ⟨w, hwpos, hwsum, hwcomb⟩ :=
      (L.indep hσ).mem_intrinsicInterior_convexHull_iff.1 hr'
    have hr1comb : r.1 = ∑ i : ↥σ, w i • (i.val).1 := by
      have h := congrArg Prod.fst hwcomb
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum] at h
      rw [← h]
      simp only [Prod.fst_sum, Prod.smul_fst]
    have hr2comb : r.2 = ∑ i : ↥σ, w i * (i.val).2 := by
      have h := congrArg Prod.snd hwcomb
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum] at h
      rw [← h]
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
    have hcomb1 : Finset.univ.affineCombination ℝ (fun i : ↥σ => (i.val).1) w = r.1 := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum, ← hr1comb]
    have haffcomb : ∀ f : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ,
        f r.1 = ∑ i : ↥σ, w i * f (i.val).1 := by
      intro f
      have h := Finset.map_affineCombination Finset.univ (fun i : ↥σ => (i.val).1) w hwsum f.toAffineMap
      rw [hcomb1, Finset.affineCombination_eq_linear_combination _ _ _ hwsum] at h
      simpa [smul_eq_mul] using h
    have hab : (aC C' hC') r.1 < (bC C' hC') r.1 := by
      have hle := haffleC C' hC' r.1 hr1hull
      have hne : (aC C' hC') r.1 ≠ (bC C' hC') r.1 := by
        intro he
        exact absurd ((hcollapseC C' hC' r.1 hr1hull).1 he) (ne_of_lt hlt)
      exact lt_of_le_of_ne hle hne
    have hr2eq : r.2 = (aC C' hC') r.1 := by
      have hform : (Φ r).2 = F1C C' hC' r.1 +
          (r.2 - (aC C' hC') r.1) / ((bC C' hC') r.1 - (aC C' hC') r.1) *
            (F2C C' hC' r.1 - F1C C' hC' r.1) := by
        rw [hΦcell C' hC' r hrC']
        exact vertInterp_snd_of_ne _ _ _ _ _ (ne_of_lt hab)
      rw [hform] at hbot
      have hne2 : ((bC C' hC') r.1 - (aC C' hC') r.1) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt hab)
      have hne3 : (F2C C' hC' r.1 - F1C C' hC' r.1) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt hlt)
      have ht1 : ((r.2 - (aC C' hC') r.1) / ((bC C' hC') r.1 - (aC C' hC') r.1)) *
          (F2C C' hC' r.1 - F1C C' hC' r.1) = 0 := by linarith
      have ht2 : (r.2 - (aC C' hC') r.1) / ((bC C' hC') r.1 - (aC C' hC') r.1) = 0 :=
        (mul_eq_zero.1 ht1).resolve_right hne3
      have ht3 : r.2 - (aC C' hC') r.1 = 0 :=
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
    rw [← hr2comb, ← haffcomb] at hsumlt
    rw [hr2eq] at hsumlt
    exact absurd hsumlt (lt_irrefl _)
  have hΦ_of_graph_top_gen : (∀ v ∈ σ, v.2 = (bC C' hC') v.1) →
      ∀ r ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)),
        (Φ r).2 = F2C C' hC' r.1 := by
    intro hgraph r hr
    have hrC' : r ∈ C' := hhullC' hr
    have hr1hull : r.1 ∈ convexHull ℝ ((sC C' hC') : Set (EuclideanSpace ℝ (Fin N0))) := by
      have hcc := hrC'
      rw [hCeqC C' hC'] at hcc
      exact (TauCeti.mem_closedRegionBetween.mp hcc).1
    have hr2eq : r.2 = (bC C' hC') r.1 := by
      obtain ⟨u, hu0, hu1, huq⟩ := Finset.mem_convexHull'.1 hr
      have hrcomb : r = ∑ v ∈ σ, u v • v := by
        rw [← huq]
      have hr1comb : r.1 = ∑ v ∈ σ, u v • v.1 := by
        rw [hrcomb]
        simp only [Prod.fst_sum, Prod.smul_fst]
      have hcomb1r : σ.affineCombination ℝ
          (fun v : EuclideanSpace ℝ (Fin N0) × ℝ => v.1) u = r.1 := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hu1]
        exact hr1comb.symm
      have h := Finset.map_affineCombination σ
        (fun v : EuclideanSpace ℝ (Fin N0) × ℝ => v.1) u hu1 ((bC C' hC').toAffineMap)
      rw [hcomb1r] at h
      have h2 : r.2 = ∑ v ∈ σ, u v * v.2 := by
        rw [hrcomb]
        simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      rw [h2]
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hu1] at h
      have h3 : (bC C' hC') r.1 = ∑ v ∈ σ, u v * ((bC C' hC') v.1) := by
        simpa [smul_eq_mul] using h
      rw [h3]
      exact Finset.sum_congr rfl (fun v hv => by rw [hgraph v hv])
    rw [hΦcell C' hC' r hrC']
    by_cases he : (aC C' hC') r.1 = (bC C' hC') r.1
    · rw [vertInterp_snd_of_eq _ _ _ _ _ he,
        (hcollapseC C' hC' r.1 hr1hull).1 he]
    · rw [vertInterp_snd_of_ne _ _ _ _ _ he, hr2eq]
      have hne2 : ((bC C' hC') r.1 - (aC C' hC') r.1) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_ne (haffleC C' hC' r.1 hr1hull)
          (fun h => he h)))
      rw [div_self hne2]
      ring
  have hΦ_of_graph_bot_gen : (∀ v ∈ σ, v.2 = (aC C' hC') v.1) →
      ∀ r ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)),
        (Φ r).2 = F1C C' hC' r.1 := by
    intro hgraph r hr
    have hrC' : r ∈ C' := hhullC' hr
    have hr1hull : r.1 ∈ convexHull ℝ ((sC C' hC') : Set (EuclideanSpace ℝ (Fin N0))) := by
      have hcc := hrC'
      rw [hCeqC C' hC'] at hcc
      exact (TauCeti.mem_closedRegionBetween.mp hcc).1
    have hr2eq : r.2 = (aC C' hC') r.1 := by
      obtain ⟨u, hu0, hu1, huq⟩ := Finset.mem_convexHull'.1 hr
      have hrcomb : r = ∑ v ∈ σ, u v • v := by
        rw [← huq]
      have hr1comb : r.1 = ∑ v ∈ σ, u v • v.1 := by
        rw [hrcomb]
        simp only [Prod.fst_sum, Prod.smul_fst]
      have hcomb1r : σ.affineCombination ℝ
          (fun v : EuclideanSpace ℝ (Fin N0) × ℝ => v.1) u = r.1 := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hu1]
        exact hr1comb.symm
      have h := Finset.map_affineCombination σ
        (fun v : EuclideanSpace ℝ (Fin N0) × ℝ => v.1) u hu1 ((aC C' hC').toAffineMap)
      rw [hcomb1r] at h
      have h2 : r.2 = ∑ v ∈ σ, u v * v.2 := by
        rw [hrcomb]
        simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      rw [h2]
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hu1] at h
      have h3 : (aC C' hC') r.1 = ∑ v ∈ σ, u v * ((aC C' hC') v.1) := by
        simpa [smul_eq_mul] using h
      rw [h3]
      exact Finset.sum_congr rfl (fun v hv => by rw [hgraph v hv])
    rw [hΦcell C' hC' r hrC']
    by_cases he : (aC C' hC') r.1 = (bC C' hC') r.1
    · rw [vertInterp_snd_of_eq _ _ _ _ _ he]
    · rw [vertInterp_snd_of_ne _ _ _ _ _ he, hr2eq]
      simp
  have hStrictp : ∀ {i j : Fin (k B0 + 2)}, i.val < j.val →
      Fext τ0 hτ0 i p.1 < Fext τ0 hτ0 j p.1 :=
    fun hij => hFextStrict τ0 hτ0 ⟨p.1, hp1K⟩ hpτ0 _ _ hij
  have hmem_section : ∀ (j0 : Fin (k B0)) (q : EuclideanSpace ℝ (Fin N0) × ℝ)
      (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))))
      (hb : bpE q.1 ∈ B0),
      (Φ q).2 = θ B0 j0 ⟨bpE q.1, hb⟩ →
      Fin.cons (Φ q).2 (bpE q.1) ∈ TauCeti.cylinder B0 '' TauCeti.sectionSet (θ B0) j0 := by
    intro j0 q hq hb hqeq
    rw [TauCeti.mem_image_cylinder]
    refine ⟨by rw [Fin.tail_cons]; exact hb, ?_⟩
    rw [TauCeti.mem_sectionSet]
    simp only [Fin.tail_cons, Fin.cons_zero]
    exact hqeq.symm
  have hmem_sector : ∀ (s0 : Fin (k B0 + 1)) (q : EuclideanSpace ℝ (Fin N0) × ℝ)
      (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))))
      (hb : bpE q.1 ∈ B0),
      (∀ i : Fin (k B0), i.castSucc < s0 → θ B0 i ⟨bpE q.1, hb⟩ < (Φ q).2) →
      (∀ i : Fin (k B0), s0 ≤ i.castSucc → (Φ q).2 < θ B0 i ⟨bpE q.1, hb⟩) →
      Fin.cons (Φ q).2 (bpE q.1) ∈ TauCeti.cylinder B0 '' TauCeti.sectorSet (θ B0) s0 := by
    intro s0 q hq hb hlow hup
    rw [TauCeti.mem_image_cylinder]
    refine ⟨by rw [Fin.tail_cons]; exact hb, ?_⟩
    rw [TauCeti.mem_sectorSet]
    simp only [Fin.tail_cons, Fin.cons_zero]
    exact ⟨hlow, hup⟩
  have hmem_sector0 : ∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ)
      (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))))
      (hb : bpE q.1 ∈ B0),
      (Φ q).2 = F1C C' hC' q.1 → L1.val = 0 →
      Fin.cons (Φ q).2 (bpE q.1) ∈
        TauCeti.cylinder B0 '' TauCeti.sectorSet (θ B0) ⟨0, by omega⟩ := by
    intro q hq hb hqeq hL0
    obtain ⟨hqτ0, hq1τ0hull, -, -, hqL⟩ := hcar q hq
    have hq1K : q.1 ∈ K0.space := by rw [← hL0space]; exact (hBoxOfL q hqL).1
    apply hmem_sector _ _ hq hb
    · intro i hi
      have h2 : i.val < 0 := hi
      exact absurd h2 (Nat.not_lt_zero _)
    · intro i _
      have h1 : θ B0 i ⟨bpE q.1, hb⟩ =
          Fext τ0 hτ0 ⟨i.val + 1, by have h3 := i.isLt; omega⟩ q.1 :=
        hθ0 i q hq hb
      have h2 : (Φ q).2 < Fext τ0 hτ0 ⟨i.val + 1, by have h3 := i.isLt; omega⟩ q.1 := by
        rw [hqeq, hF1eq0 hq1τ0hull]
        exact hFextStrict τ0 hτ0 ⟨q.1, hq1K⟩ hqτ0 L1
          ⟨i.val + 1, by have h3 := i.isLt; omega⟩ (by show L1.val < i.val + 1; omega)
      exact h2.trans_eq h1.symm
  have hmem_sector_last : ∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ)
      (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))))
      (hb : bpE q.1 ∈ B0),
      (Φ q).2 = F2C C' hC' q.1 → L2.val = k B0 + 1 →
      Fin.cons (Φ q).2 (bpE q.1) ∈
        TauCeti.cylinder B0 '' TauCeti.sectorSet (θ B0) (Fin.last (k B0)) := by
    intro q hq hb hqeq hL2top
    obtain ⟨hqτ0, hq1τ0hull, -, -, hqL⟩ := hcar q hq
    have hq1K : q.1 ∈ K0.space := by rw [← hL0space]; exact (hBoxOfL q hqL).1
    apply hmem_sector _ _ hq hb
    · intro i hi
      have h2 : i.val < k B0 := hi
      have h1 : θ B0 i ⟨bpE q.1, hb⟩ =
          Fext τ0 hτ0 ⟨i.val + 1, by have h3 := i.isLt; omega⟩ q.1 :=
        hθ0 i q hq hb
      have h3 : Fext τ0 hτ0 ⟨i.val + 1, by have h4 := i.isLt; omega⟩ q.1 < (Φ q).2 := by
        rw [hqeq, hF2eq0 hq1τ0hull]
        exact hFextStrict τ0 hτ0 ⟨q.1, hq1K⟩ hqτ0
          ⟨i.val + 1, by have h4 := i.isLt; omega⟩ L2 (by show i.val + 1 < L2.val; omega)
      exact h1.trans_lt h3
    · intro i hi
      have h2 : k B0 ≤ i.val := hi
      have h3 := i.isLt
      exact absurd h2 (by omega)
  have hmem_section_L1 : ∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ)
      (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))))
      (hb : bpE q.1 ∈ B0) (j0 : Fin (k B0)) (hj0 : j0.val + 1 = L1.val),
      (Φ q).2 = F1C C' hC' q.1 →
      Fin.cons (Φ q).2 (bpE q.1) ∈ TauCeti.cylinder B0 '' TauCeti.sectionSet (θ B0) j0 := by
    intro q hq hb j0 hj0 hqeq
    obtain ⟨-, hq1τ0hull, -, -, -⟩ := hcar q hq
    apply hmem_section _ _ hq hb
    rw [hθ0 j0 q hq hb, hqeq, hF1eq0 hq1τ0hull]
    exact congrArg (fun j => Fext τ0 hτ0 j q.1) (Fin.ext hj0.symm)
  have hmem_section_L2 : ∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ)
      (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))))
      (hb : bpE q.1 ∈ B0) (j0 : Fin (k B0)) (hj0 : j0.val + 1 = L2.val),
      (Φ q).2 = F2C C' hC' q.1 →
      Fin.cons (Φ q).2 (bpE q.1) ∈ TauCeti.cylinder B0 '' TauCeti.sectionSet (θ B0) j0 := by
    intro q hq hb j0 hj0 hqeq
    obtain ⟨-, hq1τ0hull, -, -, -⟩ := hcar q hq
    apply hmem_section _ _ hq hb
    rw [hθ0 j0 q hq hb, hqeq, hF2eq0 hq1τ0hull]
    exact congrArg (fun j => Fext τ0 hτ0 j q.1) (Fin.ext hj0.symm)
  have hmem_sector_mid : ∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ)
      (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))))
      (hb : bpE q.1 ∈ B0) (s0 : Fin (k B0 + 1)) (hs0 : s0.val = L1.val),
      F1C C' hC' q.1 < (Φ q).2 → (Φ q).2 < F2C C' hC' q.1 →
      L2.val = L1.val + 1 →
      Fin.cons (Φ q).2 (bpE q.1) ∈ TauCeti.cylinder B0 '' TauCeti.sectorSet (θ B0) s0 := by
    intro q hq hb s0 hs0 hlt1 hlt2 hL2eq
    obtain ⟨hqτ0, hq1τ0hull, -, -, hqL⟩ := hcar q hq
    have hq1K : q.1 ∈ K0.space := by rw [← hL0space]; exact (hBoxOfL q hqL).1
    apply hmem_sector _ _ hq hb
    · intro i hi
      have h2 : i.val < s0.val := hi
      have h1 : θ B0 i ⟨bpE q.1, hb⟩ =
          Fext τ0 hτ0 ⟨i.val + 1, by have h3 := i.isLt; omega⟩ q.1 :=
        hθ0 i q hq hb
      have hmono : Fext τ0 hτ0 ⟨i.val + 1, by have h3 := i.isLt; omega⟩ q.1 ≤
          Fext τ0 hτ0 L1 q.1 :=
        hFextMono τ0 hτ0 _ _ (by show i.val + 1 ≤ L1.val; omega) q.1 hq1τ0hull
      exact ((h1.trans_le hmono).trans_eq (hF1eq0 hq1τ0hull).symm).trans_lt hlt1
    · intro i hi
      have h2 : s0.val ≤ i.val := hi
      have h1 : θ B0 i ⟨bpE q.1, hb⟩ =
          Fext τ0 hτ0 ⟨i.val + 1, by have h3 := i.isLt; omega⟩ q.1 :=
        hθ0 i q hq hb
      have hmono : Fext τ0 hτ0 L2 q.1 ≤
          Fext τ0 hτ0 ⟨i.val + 1, by have h3 := i.isLt; omega⟩ q.1 :=
        hFextMono τ0 hτ0 _ _ (by show L2.val ≤ i.val + 1; omega) q.1 hq1τ0hull
      exact ((hlt2.trans_eq (hF2eq0 hq1τ0hull)).trans_le hmono).trans_eq h1.symm
  have hL1lt := L1.isLt
  have hL2lt := L2.isLt
  by_cases hLL : L1.val = L2.val
  · have hF12q : ∀ q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))),
        F1C C' hC' q.1 = F2C C' hC' q.1 := by
      intro q hq
      obtain ⟨-, hq1τ0hull, -, -, -⟩ := hcar q hq
      rw [hF1eq0 hq1τ0hull, hF2eq0 hq1τ0hull]
      congr 1
      exact Fin.ext hLL
    have hΦeq1 : ∀ q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))),
        (Φ q).2 = F1C C' hC' q.1 := by
      intro q hq
      obtain ⟨-, -, -, hΦq1, -⟩ := hcar q hq
      have hbandq := hΦmemTC C' hC' q (hhullC' (intrinsicInterior_subset hq))
      rw [TauCeti.mem_closedRegionBetween, hΦq1] at hbandq
      exact le_antisymm (hbandq.2.2.trans (hF12q q hq).ge) hbandq.2.1
    by_cases hL0 : L1.val = 0
    · exact ⟨B0, hB0D, _, TauCeti.image_cylinder_sectorSet_mem_stackCells _,
        fun q hq => hmem_sector0 q hq (hcar q hq).2.2.1 (hΦeq1 q hq) hL0⟩
    · by_cases hLtop : L1.val = k B0 + 1
      · exact ⟨B0, hB0D, _, TauCeti.image_cylinder_sectorSet_mem_stackCells _,
          fun q hq => hmem_sector_last q hq (hcar q hq).2.2.1
            ((hΦeq1 q hq).trans (hF12q q hq)) (hLL.symm.trans hLtop)⟩
      · exact ⟨B0, hB0D, _, TauCeti.image_cylinder_sectionSet_mem_stackCells _,
          fun q hq => hmem_section_L1 q hq (hcar q hq).2.2.1 ⟨L1.val - 1, by omega⟩ (by show L1.val - 1 + 1 = L1.val; omega) (hΦeq1 q hq)⟩
  · have hL2eq : L2.val = L1.val + 1 := by omega
    have hltp : F1C C' hC' p.1 < F2C C' hC' p.1 := by
      rw [hF1p, hF2p]
      exact hStrictp (by omega)
    by_cases ha : (Φ p).2 = F1C C' hC' p.1
    · have hΦeq1 : ∀ q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))),
          (Φ q).2 = F1C C' hC' q.1 :=
        fun q hq => hΦ_of_graph_bot_gen (hgraph_bot_gen p hp hltp ha) q
          (intrinsicInterior_subset hq)
      by_cases hL0 : L1.val = 0
      · exact ⟨B0, hB0D, _, TauCeti.image_cylinder_sectorSet_mem_stackCells _,
          fun q hq => hmem_sector0 q hq (hcar q hq).2.2.1 (hΦeq1 q hq) hL0⟩
      · exact ⟨B0, hB0D, _, TauCeti.image_cylinder_sectionSet_mem_stackCells _,
          fun q hq => hmem_section_L1 q hq (hcar q hq).2.2.1 ⟨L1.val - 1, by omega⟩ (by show L1.val - 1 + 1 = L1.val; omega) (hΦeq1 q hq)⟩
    · by_cases hb : (Φ p).2 = F2C C' hC' p.1
      · have hΦeq2 : ∀ q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))),
            (Φ q).2 = F2C C' hC' q.1 :=
          fun q hq => hΦ_of_graph_top_gen (hgraph_top_gen p hp hltp hb) q
            (intrinsicInterior_subset hq)
        by_cases hL2top : L2.val = k B0 + 1
        · exact ⟨B0, hB0D, _, TauCeti.image_cylinder_sectorSet_mem_stackCells _,
            fun q hq => hmem_sector_last q hq (hcar q hq).2.2.1 (hΦeq2 q hq) hL2top⟩
        · exact ⟨B0, hB0D, _, TauCeti.image_cylinder_sectionSet_mem_stackCells _,
            fun q hq => hmem_section_L2 q hq (hcar q hq).2.2.1 ⟨L2.val - 1, by omega⟩ (by show L2.val - 1 + 1 = L2.val; omega) (hΦeq2 q hq)⟩
      · have hΦstrict : ∀ q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))),
            F1C C' hC' q.1 < (Φ q).2 ∧ (Φ q).2 < F2C C' hC' q.1 := by
          intro q hq
          obtain ⟨hqτ0, hq1τ0hull, -, hΦq1, hqL⟩ := hcar q hq
          have hq1K : q.1 ∈ K0.space := by rw [← hL0space]; exact (hBoxOfL q hqL).1
          have hbandq := hΦmemTC C' hC' q (hhullC' (intrinsicInterior_subset hq))
          rw [TauCeti.mem_closedRegionBetween, hΦq1] at hbandq
          have hltq : F1C C' hC' q.1 < F2C C' hC' q.1 := by
            rw [hF1eq0 hq1τ0hull, hF2eq0 hq1τ0hull]
            exact hFextStrict τ0 hτ0 ⟨q.1, hq1K⟩ hqτ0 _ _ (by omega)
          refine ⟨lt_of_le_of_ne hbandq.2.1 ?_, lt_of_le_of_ne hbandq.2.2 ?_⟩
          · intro heq
            exact ha (hΦ_of_graph_bot_gen (hgraph_bot_gen q hq hltq heq.symm) p
              (intrinsicInterior_subset hp))
          · intro heq
            exact hb (hΦ_of_graph_top_gen (hgraph_top_gen q hq hltq heq) p
              (intrinsicInterior_subset hp))
        exact ⟨B0, hB0D, _, TauCeti.image_cylinder_sectorSet_mem_stackCells _,
          fun q hq => hmem_sector_mid q hq (hcar q hq).2.2.1 ⟨L1.val, by omega⟩ rfl
            (hΦstrict q hq).1 (hΦstrict q hq).2 hL2eq⟩

end HodgeAtoms
