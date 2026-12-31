module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.direct_sum_toModule_funOnFintype
public import Mathlib.Algebra.DirectSum.Module

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

/-- The total rational blowup decomposition map equals the graded splitting map built from
degreewise pullback and `blowupDecompositionExceptional`, after reindexing the center
`Fin (r-1)`-product as a direct sum. -/
@[blueprint "blowup_hs_isomorphism.dec_eq_graded_splitting"]
theorem blowupDecompositionMap_eq_graded_splitting
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData)
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n) :
    let TX := TopCat.of (ComplexPoint (Over.mk fX))
    let TZ := TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))
    let TB := TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))
    let φ (k : ℕ) : Cohomology ℚ TX k →ₗ[ℚ] Cohomology ℚ TB k :=
      cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap
        (Over.homMk I.blowUpπ rfl : Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX)))
    let centerDegMap (ℓ : Fin (r - 1)) (k : ℕ) :
        Cohomology ℚ TZ k →ₗ[ℚ] Cohomology ℚ TB (k + 2 * (ℓ.val + 1)) :=
      blowupDecompositionExceptional fX n r I hr hrn ℓ.val (k + 2 * (ℓ.val + 1)) (by omega) ∘ₗ
        (eqToIso (congrArg (Cohomology ℚ TZ)
          (show k = k + 2 * ℓ.val + 2 - 2 * ℓ.val - 2 by omega))).toLinearEquiv.toLinearMap
    let φStar : (⨁ k : ℕ, (Cohomology ℚ TX k : Type)) →ₗ[ℚ]
        (⨁ k : ℕ, (Cohomology ℚ TB k : Type)) :=
      DirectSum.lmap φ
    let centerMap (ℓ : Fin (r - 1)) :
        (⨁ k : ℕ, (Cohomology ℚ TZ k : Type)) →ₗ[ℚ]
          (⨁ k : ℕ, (Cohomology ℚ TB k : Type)) :=
      DirectSum.toModule ℚ ℕ _ fun k =>
        (DirectSum.lof ℚ ℕ (fun m => (Cohomology ℚ TB m : Type)) (k + 2 * (ℓ.val + 1))).comp
          (centerDegMap ℓ k)
    let eFin :
        (⨁ _ : Fin (r - 1), ⨁ k : ℕ, (Cohomology ℚ TZ k : Type)) ≃ₗ[ℚ]
          (Fin (r - 1) → ⨁ k : ℕ, (Cohomology ℚ TZ k : Type)) :=
      DirectSum.linearEquivFunOnFintype ℚ (Fin (r - 1))
        (fun _ => ⨁ k : ℕ, (Cohomology ℚ TZ k : Type))
    let VX := ⨁ k : ℕ, (Cohomology ℚ TX k : Type)
    let VZ := ⨁ k : ℕ, (Cohomology ℚ TZ k : Type)
    let VB := ⨁ k : ℕ, (Cohomology ℚ TB k : Type)
    let splittingMap : (VX × (⨁ _ : Fin (r - 1), VZ)) →ₗ[ℚ] VB :=
      φStar.comp (LinearMap.fst ℚ VX (⨁ _ : Fin (r - 1), VZ)) +
        (DirectSum.toModule ℚ (Fin (r - 1)) VB centerMap).comp
          (LinearMap.snd ℚ VX (⨁ _ : Fin (r - 1), VZ))
    let idVX : VX →ₗ[ℚ] VX := LinearMap.id
    blowupDecompositionMap fX n r I hr hrn =
      splittingMap.comp (LinearMap.prodMap idVX eFin.symm.toLinearMap) := by
  intro TX TZ TB φ centerDegMap φStar centerMap eFin VX VZ VB splittingMap idVX
  have hbase : (blowupDecompositionMapComponents fX n r I hr hrn).1 = φStar :=
    blowupDecompositionMapComponents_fst_eq_lmap fX n r I hr hrn
  have hcenter : ∀ l : Fin (r - 1), (blowupDecompositionMapComponents fX n r I hr hrn).2 l =
      centerMap l := by
    intro l
    apply LinearMap.ext
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | of d z =>
      show (blowupDecompositionMapComponents fX n r I hr hrn).2 l
          (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TZ i : Type)) d z) =
        centerMap l (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TZ i : Type)) d z)
      have h := LinearMap.congr_fun
        (blowupDecompositionMapComponents_snd_lof fX n r I hr hrn l d) z
      simp only [LinearMap.comp_apply] at h
      have h2 : centerMap l (DirectSum.lof ℚ ℕ
            (fun i => (Cohomology ℚ TZ i : Type)) d z) =
          DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TB i : Type)) (d + 2 * (l.val + 1))
            (centerDegMap l d z) := by
        show DirectSum.toModule ℚ ℕ VB
            (fun k => (DirectSum.lof ℚ ℕ (fun m => (Cohomology ℚ TB m : Type))
              (k + 2 * (l.val + 1))).comp (centerDegMap l k))
            (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ TZ i : Type)) d z) = _
        simp only [DirectSum.toModule_lof, LinearMap.comp_apply]
      exact h.trans h2.symm
    | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]
  apply LinearMap.ext
  intro p
  obtain ⟨a, b⟩ := p
  have hb : b = ∑ l : Fin (r - 1), LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l (b l) := by
    simp_rw [LinearMap.single_apply]
    exact (LinearMap.sum_single_apply (fun _ : Fin (r - 1) => VZ) b).symm
  have hdec : blowupDecompositionMap fX n r I hr hrn (a, b) =
      φStar a + ∑ l : Fin (r - 1), centerMap l (b l) := by
    have h1 : blowupDecompositionMap fX n r I hr hrn (a, b) =
        blowupDecompositionMap fX n r I hr hrn (LinearMap.inl ℚ _ _ a) +
        blowupDecompositionMap fX n r I hr hrn (LinearMap.inr ℚ _ _ b) := by
      rw [← map_add]
      congr 1
      simp [LinearMap.inl_apply, LinearMap.inr_apply]
    rw [h1]
    congr 1
    · have hf := LinearMap.congr_fun
        (blowupDecompositionMapComponents_fst fX n r I hr hrn) a
      simp only [LinearMap.comp_apply] at hf
      rw [← hf, hbase]
    · calc blowupDecompositionMap fX n r I hr hrn (LinearMap.inr ℚ _ _ b)
          = blowupDecompositionMap fX n r I hr hrn
              (LinearMap.inr ℚ _ _ (∑ l : Fin (r - 1),
                LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l (b l))) := by
            conv_lhs => rw [hb]
        _ = ∑ l : Fin (r - 1), centerMap l (b l) := by
            simp only [map_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hs := LinearMap.congr_fun
              (blowupDecompositionMapComponents_snd fX n r I hr hrn l) (b l)
            simp only [LinearMap.comp_apply] at hs
            rw [← hs, hcenter l]
  rw [hdec]
  show φStar a + ∑ l : Fin (r - 1), centerMap l (b l) =
    φStar a + DirectSum.toModule ℚ (Fin (r - 1)) VB centerMap (eFin.symm b)
  congr 1
  exact (directSum_toModule_funOnFintype (R := ℚ) (ι := Fin (r - 1))
    (M := ⨁ k : ℕ, (Cohomology ℚ TZ k : Type))
    (N := ⨁ k : ℕ, (Cohomology ℚ TB k : Type)) centerMap b).symm

end HodgeAtoms
