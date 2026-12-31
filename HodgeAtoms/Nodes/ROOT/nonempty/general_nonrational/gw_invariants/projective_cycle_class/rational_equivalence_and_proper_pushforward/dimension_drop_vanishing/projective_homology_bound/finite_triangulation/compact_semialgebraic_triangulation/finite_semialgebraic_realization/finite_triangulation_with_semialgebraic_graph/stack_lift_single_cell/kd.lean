module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
public import TauCeti.Analysis.Convex.RegionBetween
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Analysis.Convex.OpenSimplex

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftKD {n N0 : ℕ} {C0 : ℝ}
    {𝒟 : Set (Set (Fin n → ℝ))}
    {L0 K0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    {L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0) × ℝ)}
    {Sfam : Set (Finset (EuclideanSpace ℝ (Fin N0)) × (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ))}
    {bpS : K0.space → (Fin n → ℝ)}
    {sC : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → Finset (EuclideanSpace ℝ (Fin N0))}
    {F1C F2C : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → EuclideanSpace ℝ (Fin N0) → ℝ}
    {aC bC : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)}
    {Φ Ψ : EuclideanSpace ℝ (Fin N0) × ℝ → EuclideanSpace ℝ (Fin N0) × ℝ}
    {bpE : EuclideanSpace ℝ (Fin N0) → (Fin n → ℝ)}
    {rec : EuclideanSpace ℝ (Fin N0) × ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    {u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)}
    {Dom : ↥𝒟 → Set (EuclideanSpace ℝ (Fin N0) × ℝ)}
    (hL0space : L0.space = K0.space)
    (hLspace : L.space = ⋃₀ TauCeti.rectilinearCells Sfam)
    (hDomFace : ∀ (D : ↥𝒟) (σ : Finset (EuclideanSpace ℝ (Fin N0) × ℝ)) (hσ : σ ∈ L.faces)
      (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) →
      p ∈ Dom D → convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ⊆ Dom D)
    (hRectFin : (TauCeti.rectilinearCells Sfam).Finite)
    (hLrestrict : ∀ C ∈ TauCeti.rectilinearCells Sfam,
      (L.restrict C).space = C ∧ (L.restrict C).faces.Finite)
    (hLfaces : ∀ t ∈ L.faces, ∃ C ∈ TauCeti.rectilinearCells Sfam,
      (t : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) ⊆ C)
    (hsC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam), sC C hC ∈ L0.faces)
    (hCeqC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      C = TauCeti.closedRegionBetween (⇑(aC C hC)) (⇑(bC C hC))
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (hΦcontC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam), ContinuousOn Φ C)
    (hΨcontTC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      ContinuousOn Ψ (TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))))))
    (hF1contC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      ContinuousOn (F1C C hC) (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (hF2contC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      ContinuousOn (F2C C hC) (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (hbpE : ∀ (x : EuclideanSpace ℝ (Fin N0)) (hx : x ∈ K0.space),
      bpE x = bpS ⟨x, hx⟩)
    (hbpScont : Continuous bpS)
    (hBoxOfL : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ), p ∈ L.space →
      p.1 ∈ L0.space ∧ p.2 ∈ Set.Icc (-C0) C0)
    (hrecU : ∀ (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      u (WithLp.ofLp (rec q)) = Fin.cons q.2 (bpE q.1))
    (hDomSub : ∀ D : ↥𝒟, Dom D ⊆ L.space)
    (hΦfst : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ), p.1 ∈ L0.space →
      p.2 ∈ Set.Icc (-C0) C0 → (Φ p).1 = p.1) :
    ∃ (eTot : (EuclideanSpace ℝ (Fin N0) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N0 + 1)))
      (eTotHomeo : (EuclideanSpace ℝ (Fin N0) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin (N0 + 1)))
      (KD : ↥𝒟 → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (N0 + 1))))
      (hfTot : ∀ D : ↥𝒟, Set.InjOn (⇑eTot) (L.restrictConvexHull (Dom D)).space)
      (haffTot : ∀ D : ↥𝒟, ∀ s ∈ (L.restrictConvexHull (Dom D)).faces,
        ∃ g : (EuclideanSpace ℝ (Fin N0) × ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (N0 + 1)),
          Set.EqOn (⇑eTot) g (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0) × ℝ)))),
      (∀ p, eTotHomeo p = eTot p) ∧
      KD = (fun D => (L.restrictConvexHull (Dom D)).map (⇑eTot) (hfTot D) (haffTot D)) ∧
      (∀ D : ↥𝒟, (KD D).space = eTot '' Dom D) ∧
      (∀ (D : ↥𝒟) (x : (KD D).space), eTot.symm x.val ∈ Dom D) ∧
      L.faces.Finite ∧ (∀ D : ↥𝒟, (KD D).faces.Finite) ∧
      ContinuousOn Φ L.space ∧
      ContinuousOn Ψ (⋃ C : ↥(TauCeti.rectilinearCells Sfam),
        TauCeti.closedRegionBetween (F1C C.val C.property) (F2C C.val C.property)
          (convexHull ℝ ((sC C.val C.property) : Set (EuclideanSpace ℝ (Fin N0))))) ∧
      ContinuousOn bpE K0.space ∧ ContinuousOn (fun p => rec (Φ p)) L.space := by
  set eTot : (EuclideanSpace ℝ (Fin N0) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N0 + 1)) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N0)))
      ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 1)).toLinearEquiv.trans
        (LinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm).trans
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N0) (m := 1)).symm.toContinuousLinearEquiv.toLinearEquiv with heTotdef
  set eTotHomeo : (EuclideanSpace ℝ (Fin N0) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin (N0 + 1)) :=
    eTot.toContinuousLinearEquiv.toHomeomorph with heTotHomeodef
  have heTotHomeo_apply : ∀ p, eTotHomeo p = eTot p := fun p => rfl
  have hfTot : ∀ D : ↥𝒟, Set.InjOn (⇑eTot) (L.restrictConvexHull (Dom D)).space :=
    fun D => eTot.injective.injOn
  have haffTot : ∀ D : ↥𝒟, ∀ s ∈ (L.restrictConvexHull (Dom D)).faces,
      ∃ g : (EuclideanSpace ℝ (Fin N0) × ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (N0 + 1)),
        Set.EqOn (⇑eTot) g (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) :=
    fun D s _ => ⟨eTot.toLinearMap.toAffineMap, fun x _ => rfl⟩
  set KD : ↥𝒟 → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (N0 + 1))) :=
    fun D => (L.restrictConvexHull (Dom D)).map (⇑eTot) (hfTot D) (haffTot D) with hKDdef
  have hKDspace : ∀ D : ↥𝒟, (KD D).space = eTot '' Dom D := by
    intro D
    rw [hKDdef, Geometry.SimplicialComplex.space_map,
      Geometry.SimplicialComplex.space_restrictConvexHull (K := L) (B := Dom D)
        (fun s hs hne => by
          obtain ⟨x, hx1, hx2⟩ := hne
          exact hDomFace D s hs x hx1 hx2)]
    exact congrArg (⇑eTot '' ·) (Set.inter_eq_right.mpr (fun x hx => hDomSub D hx))
  have hpre : ∀ (D : ↥𝒟) (x : (KD D).space), eTot.symm x.val ∈ Dom D := by
    intro D x
    have hx2 : x.val ∈ eTot '' Dom D := by
      rw [← hKDspace D]
      exact x.property
    obtain ⟨p, hp, hpx⟩ := hx2
    rw [← hpx, LinearEquiv.symm_apply_apply]
    exact hp
  have hLfin : L.faces.Finite := by
    refine Set.Finite.subset (hRectFin.biUnion (fun C hC => (hLrestrict C hC).2)) ?_
    intro σ hσ
    obtain ⟨C, hC, hσC⟩ := hLfaces σ hσ
    exact Set.mem_biUnion hC (Geometry.SimplicialComplex.mem_restrict_faces.mpr ⟨hσ, hσC⟩)
  have hKDfin : ∀ D : ↥𝒟, (KD D).faces.Finite := by
    intro D
    rw [hKDdef, Geometry.SimplicialComplex.finite_faces_map_iff]
    exact hLfin.subset (fun s hs =>
      (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.mp hs).1)
  haveI : Fintype ↥(TauCeti.rectilinearCells Sfam) := hRectFin.fintype
  have hΦcontL : ContinuousOn Φ L.space := by
    have h : ContinuousOn Φ (⋃ C : ↥(TauCeti.rectilinearCells Sfam),
        (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))) :=
      LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun C => by
        rw [hCeqC C.val C.property]
        exact TauCeti.isClosed_closedRegionBetween
          ((sC C.val C.property).finite_toSet.isClosed_convexHull ℝ)
          ((aC C.val C.property).continuous.continuousOn)
          ((bC C.val C.property).continuous.continuousOn))
      (fun C => hΦcontC C.val C.property)
    rw [hLspace]
    simpa [Set.sUnion_eq_iUnion] using h
  have hΨcontU : ContinuousOn Ψ (⋃ C : ↥(TauCeti.rectilinearCells Sfam),
      TauCeti.closedRegionBetween (F1C C.val C.property) (F2C C.val C.property)
        (convexHull ℝ ((sC C.val C.property) : Set (EuclideanSpace ℝ (Fin N0))))) :=
    LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun C => TauCeti.isClosed_closedRegionBetween
        ((sC C.val C.property).finite_toSet.isClosed_convexHull ℝ)
        (hF1contC C.val C.property) (hF2contC C.val C.property))
      (fun C => hΨcontTC C.val C.property)
  have hbpEcont : ContinuousOn bpE K0.space := by
    rw [continuousOn_iff_continuous_restrict]
    have hfun : K0.space.domRestrict bpE = bpS := by
      funext x
      exact hbpE x.val x.property
    rw [hfun]
    exact hbpScont
  have hrecΦcont : ContinuousOn (fun p => rec (Φ p)) L.space := by
    have hEq : Set.EqOn (fun p => rec (Φ p))
        (fun p => WithLp.toLp 2 (u.symm (Fin.cons (Φ p).2 (bpE p.1)))) L.space := by
      intro p hp
      have hbox := hBoxOfL p hp
      show rec (Φ p) = WithLp.toLp 2 (u.symm (Fin.cons (Φ p).2 (bpE p.1)))
      have e1 : u (WithLp.ofLp (rec (Φ p))) = Fin.cons (Φ p).2 (bpE p.1) := by
        rw [hrecU, hΦfst p hbox.1 hbox.2]
      have e2 : u (WithLp.ofLp (WithLp.toLp 2 (u.symm (Fin.cons (Φ p).2 (bpE p.1))))) =
          Fin.cons (Φ p).2 (bpE p.1) := by
        rw [WithLp.ofLp_toLp, LinearEquiv.apply_symm_apply]
      have e3 : WithLp.ofLp (rec (Φ p)) =
          WithLp.ofLp (WithLp.toLp 2 (u.symm (Fin.cons (Φ p).2 (bpE p.1)))) :=
        u.injective (e1.trans e2.symm)
      have e4 := congrArg (WithLp.toLp 2) e3
      rwa [WithLp.toLp_ofLp, WithLp.toLp_ofLp] at e4
    refine ContinuousOn.congr ?_ hEq
    have hΦ2 : ContinuousOn (fun p => (Φ p).2) L.space :=
      continuous_snd.continuousOn.comp hΦcontL (Set.mapsTo_univ _ _)
    have hbpE1 : ContinuousOn (fun p => bpE p.1) L.space :=
      hbpEcont.comp continuous_fst.continuousOn (fun p hp => by
        rw [← hL0space]
        exact (hBoxOfL p hp).1)
    have hcons : ContinuousOn (fun p => Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (Φ p).2 (bpE p.1)) L.space :=
      (Continuous.finCons (A := fun _ : Fin (n + 1) => ℝ) continuous_fst
        continuous_snd).continuousOn.comp (hΦ2.prodMk hbpE1) (Set.mapsTo_univ _ _)
    have hu : Continuous (fun w : Fin (n + 1) → ℝ => u.symm w) :=
      LinearMap.continuous_of_finiteDimensional u.symm.toLinearMap
    have htoLp : Continuous (WithLp.toLp 2 : (Fin (n + 1) → ℝ) →
        EuclideanSpace ℝ (Fin (n + 1))) :=
      PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)
    exact (htoLp.continuousOn.comp hu.continuousOn (Set.mapsTo_univ _ _)).comp
      hcons (Set.mapsTo_univ _ _)
  exact ⟨eTot, eTotHomeo, KD, hfTot, haffTot, heTotHomeo_apply, hKDdef, hKDspace, hpre, hLfin, hKDfin, hΦcontL, hΨcontU, hbpEcont, hrecΦcont⟩

end HodgeAtoms
