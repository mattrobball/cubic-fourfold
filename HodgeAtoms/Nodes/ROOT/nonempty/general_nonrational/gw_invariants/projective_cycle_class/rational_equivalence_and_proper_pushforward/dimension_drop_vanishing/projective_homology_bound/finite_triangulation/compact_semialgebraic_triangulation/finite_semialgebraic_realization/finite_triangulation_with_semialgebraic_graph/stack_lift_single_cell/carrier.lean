module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
public import TauCeti.Analysis.Convex.RegionBetween
public import TauCeti.Analysis.Convex.OpenSimplex
public import Mathlib.Topology.ContinuousOn
public import TauCeti.Algebra.BigOperators.Finset.Filter

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftCarrierMono {N0 : ℕ}
    {L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0) × ℝ)}
    {L0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    {Sfam : Set (Finset (EuclideanSpace ℝ (Fin N0)) × (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ))}
    (sC : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → Finset (EuclideanSpace ℝ (Fin N0)))
    (hsC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam), sC C hC ∈ L0.faces)
    (aC bC : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ))
    (hCeqC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      C = TauCeti.closedRegionBetween (⇑(aC C hC)) (⇑(bC C hC))
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))))) :
    ∀ (σ : Finset (EuclideanSpace ℝ (Fin N0) × ℝ)) (hσ : σ ∈ L.faces)
      (p q : EuclideanSpace ℝ (Fin N0) × ℝ)
      (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))))
      (hq : q ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)))
      (C' : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) (hC' : C' ∈ TauCeti.rectilinearCells Sfam)
      (hσC' : (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ⊆ C')
      (τ0 : Finset (EuclideanSpace ℝ (Fin N0))) (hτ0 : τ0 ∈ L0.faces)
      (hτ0s : τ0 ⊆ sC C' hC')
      (hpτ0 : p.1 ∈ intrinsicInterior ℝ (convexHull ℝ (τ0 : Set (EuclideanSpace ℝ (Fin N0))))),
      q.1 ∈ convexHull ℝ (τ0 : Set (EuclideanSpace ℝ (Fin N0))) := by
  classical
    intro σ hσ p q hp hq C' hC' hσC' τ0 hτ0 hτ0s hpτ0
    -- Each vertex of `σ` projects into the hull of the base face of `C'`.
    have hv1 : ∀ v ∈ σ, v.1 ∈ convexHull ℝ
        ((sC C' hC') : Set (EuclideanSpace ℝ (Fin N0))) := by
      intro v hv
      have hvC : v ∈ C' := hσC' (Finset.mem_coe.mpr hv)
      rw [hCeqC C' hC'] at hvC
      exact (TauCeti.mem_closedRegionBetween.mp hvC).1
    have hrange_sC : Set.range (Subtype.val : ↥(sC C' hC') →
        EuclideanSpace ℝ (Fin N0)) = ((sC C' hC') : Set (EuclideanSpace ℝ (Fin N0))) := by
      rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
    have hrange_τ0 : Set.range (Subtype.val : ↥τ0 → EuclideanSpace ℝ (Fin N0)) =
        (τ0 : Set (EuclideanSpace ℝ (Fin N0))) := by
      rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
    have hrange_σ : Set.range (Subtype.val : ↥σ → EuclideanSpace ℝ (Fin N0) × ℝ) =
        (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) := by
      rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
    -- Positive weights for `p` over `σ`, projected to the base.
    have hp' : p ∈ intrinsicInterior ℝ (convexHull ℝ
        (Set.range (Subtype.val : ↥σ → EuclideanSpace ℝ (Fin N0) × ℝ))) := by
      rwa [hrange_σ]
    obtain ⟨w, hwpos, hwsum, hwcomb⟩ :=
      (L.indep hσ).mem_intrinsicInterior_convexHull_iff.1 hp'
    have hp1 : p.1 = ∑ i : ↥σ, w i • (i.val).1 := by
      have h := congrArg Prod.fst hwcomb
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum] at h
      rw [← h]
      simp only [Prod.fst_sum, Prod.smul_fst]
    -- Barycentric coordinates over the base face `sC C' hC'`.
    obtain ⟨B, -, hBright, -⟩ :=
      (L0.indep (hsC C' hC')).exists_affineMap_barycentricCoord
    have hBcoord : ∀ x ∈ convexHull ℝ ((sC C' hC') : Set (EuclideanSpace ℝ (Fin N0))),
        (∀ j, 0 ≤ B x j) ∧ ∑ j, B x j = 1 ∧
          ∑ j, B x j • (j : EuclideanSpace ℝ (Fin N0)) = x := by
      intro x hx
      have hx' : x ∈ convexHull ℝ (Set.range (Subtype.val : ↥(sC C' hC') →
          EuclideanSpace ℝ (Fin N0))) := by rwa [hrange_sC]
      obtain ⟨hxmem, hxsum⟩ := hBright x hx'
      obtain ⟨h1, h2⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.1 hxmem
      exact ⟨h1, h2, hxsum⟩
    have hp1hullsC : p.1 ∈ convexHull ℝ ((sC C' hC') : Set (EuclideanSpace ℝ (Fin N0))) :=
      convexHull_mono (Finset.coe_subset.mpr hτ0s) (intrinsicInterior_subset hpτ0)
    obtain ⟨hpnn, hpsum, hpcomb⟩ := hBcoord p.1 hp1hullsC
    -- The barycentric coordinates of `p.1` are the `w`-mixture of those of the vertices.
    have hb : ∀ j : ↥(sC C' hC'), B p.1 j = ∑ i : ↥σ, w i * B (i.val).1 j := by
      have hsum2 : ∑ j : ↥(sC C' hC'), (∑ i : ↥σ, w i * B (i.val).1 j) = 1 := by
        rw [Finset.sum_comm]
        calc ∑ i : ↥σ, ∑ j : ↥(sC C' hC'), w i * B (i.val).1 j
            = ∑ i : ↥σ, w i * (∑ j : ↥(sC C' hC'), B (i.val).1 j) :=
              Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
          _ = ∑ i : ↥σ, w i :=
              Finset.sum_congr rfl (fun i _ => by
                rw [(hBcoord _ (hv1 _ i.property)).2.1, mul_one])
          _ = 1 := hwsum
      have hcomb2 : (∑ j : ↥(sC C' hC'), (∑ i : ↥σ, w i * B (i.val).1 j) •
          (j : EuclideanSpace ℝ (Fin N0))) = p.1 := by
        calc (∑ j : ↥(sC C' hC'), (∑ i : ↥σ, w i * B (i.val).1 j) •
              (j : EuclideanSpace ℝ (Fin N0)))
            = ∑ j : ↥(sC C' hC'), ∑ i : ↥σ, (w i * B (i.val).1 j) •
                (j : EuclideanSpace ℝ (Fin N0)) :=
              Finset.sum_congr rfl (fun j _ => Finset.sum_smul)
          _ = ∑ i : ↥σ, ∑ j : ↥(sC C' hC'), (w i * B (i.val).1 j) •
                (j : EuclideanSpace ℝ (Fin N0)) := Finset.sum_comm
          _ = ∑ i : ↥σ, w i • (∑ j : ↥(sC C' hC'), B (i.val).1 j •
                (j : EuclideanSpace ℝ (Fin N0))) :=
              Finset.sum_congr rfl (fun i _ => by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl (fun j _ => mul_smul _ _ _))
          _ = ∑ i : ↥σ, w i • (i.val).1 :=
              Finset.sum_congr rfl (fun i _ => by
                rw [(hBcoord _ (hv1 _ i.property)).2.2])
          _ = p.1 := hp1.symm
      have heq := (L0.indep (hsC C' hC')).affineCombination_eq_iff_eq hpsum hsum2
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hpsum,
        Finset.affineCombination_eq_linear_combination _ _ _ hsum2, hpcomb, hcomb2] at heq
      intro j
      exact heq.mp rfl j (Finset.mem_univ j)
    -- The weights of `p.1` over `τ0`, extended by zero to `sC C' hC'`.
    have hpτ0' : p.1 ∈ intrinsicInterior ℝ (convexHull ℝ
        (Set.range (Subtype.val : ↥τ0 → EuclideanSpace ℝ (Fin N0)))) := by
      rwa [hrange_τ0]
    obtain ⟨wc, wcpos, wcsum, wccomb⟩ :=
      (L0.indep hτ0).mem_intrinsicInterior_convexHull_iff.1 hpτ0'
    have hp1τ : p.1 = ∑ k : ↥τ0, wc k • (k : EuclideanSpace ℝ (Fin N0)) := by
      rw [← wccomb, Finset.affineCombination_eq_linear_combination _ _ _ wcsum]
    set e : {j : ↥(sC C' hC') // (j : EuclideanSpace ℝ (Fin N0)) ∈ τ0} ≃ ↥τ0 :=
      { toFun := fun j => ⟨j.1.1, j.2⟩
        invFun := fun k => ⟨⟨k.1, hτ0s k.2⟩, k.2⟩
        left_inv := fun j => rfl
        right_inv := fun k => rfl } with hedef
    set c : ↥(sC C' hC') → ℝ := fun j =>
      if h : (j : EuclideanSpace ℝ (Fin N0)) ∈ τ0 then wc ⟨j.1, h⟩ else 0 with hcdef
    have hc0 : ∀ j : ↥(sC C' hC'), (j : EuclideanSpace ℝ (Fin N0)) ∉ τ0 → c j = 0 := by
      intro j hj
      simp [hcdef, hj]
    have hcsum : ∑ j : ↥(sC C' hC'), c j = 1 := by
      have h1 : ∑ j : ↥(sC C' hC'), c j =
          ∑ j : {j : ↥(sC C' hC') // (j : EuclideanSpace ℝ (Fin N0)) ∈ τ0}, c j.1 :=
        (Finset.sum_subtype_eq_sum_of_mem Finset.univ (fun j _ => Finset.mem_univ j) c
          (fun j _ hj => hc0 j hj)).symm
      rw [h1, Fintype.sum_equiv e (fun j => c j.1) wc (fun j => by
        simp only [hcdef, hedef, Equiv.coe_fn_mk]
        rw [dif_pos j.2])]
      exact wcsum
    have hccomb : ∑ j : ↥(sC C' hC'), c j • (j : EuclideanSpace ℝ (Fin N0)) = p.1 := by
      have h1 : ∑ j : ↥(sC C' hC'), c j • (j : EuclideanSpace ℝ (Fin N0)) =
          ∑ j : {j : ↥(sC C' hC') // (j : EuclideanSpace ℝ (Fin N0)) ∈ τ0},
            c j.1 • (j.1 : EuclideanSpace ℝ (Fin N0)) :=
        (Finset.sum_subtype_eq_sum_of_mem Finset.univ (fun j _ => Finset.mem_univ j)
          (fun j => c j • (j : EuclideanSpace ℝ (Fin N0)))
          (fun j _ hj => by rw [hc0 j hj, zero_smul])).symm
      rw [h1, Fintype.sum_equiv e
        (fun j => c j.1 • (j.1 : EuclideanSpace ℝ (Fin N0)))
        (fun k => wc k • (k : EuclideanSpace ℝ (Fin N0))) (fun j => by
          simp only [hcdef, hedef, Equiv.coe_fn_mk]
          rw [dif_pos j.2])]
      exact hp1τ.symm
    -- Hence the coordinates of `p.1` vanish outside `τ0`.
    have hsupp : ∀ j : ↥(sC C' hC'), (j : EuclideanSpace ℝ (Fin N0)) ∉ τ0 →
        B p.1 j = 0 := by
      have heq := (L0.indep (hsC C' hC')).affineCombination_eq_iff_eq hpsum hcsum
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hpsum,
        Finset.affineCombination_eq_linear_combination _ _ _ hcsum, hpcomb, hccomb] at heq
      intro j hj
      rw [heq.mp rfl j (Finset.mem_univ j)]
      exact hc0 j hj
    -- Each vertex of `σ` projects into the hull of `τ0`.
    have hxv : ∀ i : ↥σ, (i.val).1 ∈ convexHull ℝ ((τ0 : Set (EuclideanSpace ℝ (Fin N0)))) := by
      intro i
      obtain ⟨hBnn, hBsum, hBcomb⟩ := hBcoord (i.val).1 (hv1 _ i.property)
      have hzero : ∀ j : ↥(sC C' hC'), (j : EuclideanSpace ℝ (Fin N0)) ∉ τ0 →
          B (i.val).1 j = 0 := by
        intro j hj
        have hab := hb j
        rw [hsupp j hj] at hab
        have hterm : ∀ i' : ↥σ, w i' * B (i'.val).1 j = 0 := by
          intro i'
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
            mul_nonneg (hwpos i').le ((hBcoord _ (hv1 _ i'.property)).1 j))).1
            hab.symm i' (Finset.mem_univ i')
        exact (mul_eq_zero.1 (hterm i)).resolve_left (hwpos i).ne'
      have hsum1 : ∑ j ∈ Finset.univ.filter
          (fun j : ↥(sC C' hC') => (j : EuclideanSpace ℝ (Fin N0)) ∈ τ0),
          B (i.val).1 j = 1 := by
        rw [← hBsum]
        exact Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj =>
          hzero j (by simpa using hj))
      have hcomb2 : ∑ j ∈ Finset.univ.filter
            (fun j : ↥(sC C' hC') => (j : EuclideanSpace ℝ (Fin N0)) ∈ τ0),
            B (i.val).1 j • (j : EuclideanSpace ℝ (Fin N0)) = (i.val).1 :=
        (Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => by
          rw [hzero j (by simpa using hj), zero_smul])).trans hBcomb
      rw [← hcomb2]
      exact (convex_convexHull ℝ _).sum_mem (fun j _ => hBnn j) hsum1
        (fun j hj => subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.1 hj).2))
    -- Project `q` onto the base.
    have hfstσ : Prod.fst '' (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ⊆
        convexHull ℝ ((τ0 : Set (EuclideanSpace ℝ (Fin N0)))) := by
      rintro _ ⟨v, hv, rfl⟩
      exact hxv ⟨v, Finset.mem_coe.mp hv⟩
    have hq1 : q.1 ∈ convexHull ℝ
        (Prod.fst '' (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) := by
      have himg := LinearMap.image_convexHull
        (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin N0)) ℝ)
        (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      have hmem : (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin N0)) ℝ) q ∈
          (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin N0)) ℝ) ''
            convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) :=
        ⟨q, hq, rfl⟩
      rw [himg] at hmem
      exact hmem
    exact convexHull_min hfstσ (convex_convexHull ℝ _) hq1
  -- Alignment: a face whose interior meets `Dom D` is contained in `Dom D`.

end HodgeAtoms
