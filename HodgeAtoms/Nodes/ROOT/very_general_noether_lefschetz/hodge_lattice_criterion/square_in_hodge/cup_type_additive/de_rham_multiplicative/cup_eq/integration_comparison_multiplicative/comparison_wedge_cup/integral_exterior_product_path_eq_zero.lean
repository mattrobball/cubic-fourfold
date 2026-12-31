module

public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.SmoothSingular.Integral
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Basic

public section

open scoped Manifold ContDiff

namespace HodgeAtoms

theorem integral_exteriorProduct_path_eq_zero
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (k l i j : ℕ)
    (hij : i + j = k + l)
    (hik : i ≠ k)
    (alpha : TauCeti.complexClosedForms I M k)
    (beta : TauCeti.complexClosedForms I M l)
    (om : TauCeti.complexClosedForms (I.prod I) (M × M) (k + l))
    (homw : (om : TauCeti.SmoothForm (I.prod I) (M × M) ℂ (k + l)) =
      TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst
          (alpha : TauCeti.SmoothForm I M ℂ k))
        (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd
          (beta : TauCeti.SmoothForm I M ℂ l)))
    (x : TauCeti.SmoothSimplex I M i)
    (y : TauCeti.SmoothSimplex I M j)
    (f : Fin (k + l + 1) → Fin (i + 1))
    (g : Fin (k + l + 1) → Fin (j + 1))
    (σ : TauCeti.SmoothSimplex (I.prod I) (M × M) (k + l))
    (hσ : ∀ z : TauCeti.fullSimplex (k + l),
      (x.extension (TauCeti.simplexMapAmbient f z),
        y.extension (TauCeti.simplexMapAmbient g z)) = σ.toContinuousMap z) :
    σ.integral om.val.val = 0 := by
  have hSAf : ∀ t ∈ TauCeti.fullSimplex (k + l),
      MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin i)) (TauCeti.simplexMapAmbient f)
        (TauCeti.fullSimplex (k + l)) t := by
    intro t _
    rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
    exact ((TauCeti.simplexMapAmbient f).differentiable t).differentiableWithinAt
  have hSAg : ∀ t ∈ TauCeti.fullSimplex (k + l),
      MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin j)) (TauCeti.simplexMapAmbient g)
        (TauCeti.fullSimplex (k + l)) t := by
    intro t _
    rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
    exact ((TauCeti.simplexMapAmbient g).differentiable t).differentiableWithinAt
  have hExtx : ∀ t ∈ TauCeti.fullSimplex (k + l),
      MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin i)) I x.extension
        (TauCeti.fullSimplex i) (TauCeti.simplexMapAmbient f t) := by
    intro t ht
    exact (x.contMDiffOn_extension _ (TauCeti.mapsTo_simplexMapAmbient f ht)).mdifferentiableWithinAt
      (by simp)
  have hExty : ∀ t ∈ TauCeti.fullSimplex (k + l),
      MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I y.extension
        (TauCeti.fullSimplex j) (TauCeti.simplexMapAmbient g t) := by
    intro t ht
    exact (y.contMDiffOn_extension _ (TauCeti.mapsTo_simplexMapAmbient g ht)).mdifferentiableWithinAt
      (by simp)
  have hcomp1 : ∀ t ∈ TauCeti.fullSimplex (k + l),
      MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) I
        (fun t => x.extension (TauCeti.simplexMapAmbient f t))
        (TauCeti.fullSimplex (k + l)) t := by
    intro t ht
    exact MDifferentiableWithinAt.comp t (hExtx t ht) (hSAf t ht)
      (fun s hs => TauCeti.mapsTo_simplexMapAmbient f hs)
  have hcomp2 : ∀ t ∈ TauCeti.fullSimplex (k + l),
      MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) I
        (fun t => y.extension (TauCeti.simplexMapAmbient g t))
        (TauCeti.fullSimplex (k + l)) t := by
    intro t ht
    exact MDifferentiableWithinAt.comp t (hExty t ht) (hSAg t ht)
      (fun s hs => TauCeti.mapsTo_simplexMapAmbient g hs)
  have hPdiff : ∀ t ∈ TauCeti.fullSimplex (k + l),
      MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
        (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
          y.extension (TauCeti.simplexMapAmbient g t)))
        (TauCeti.fullSimplex (k + l)) t := by
    intro t ht
    exact (hcomp1 t ht).prodMk (hcomp2 t ht)
  have hfst : ∀ t : EuclideanSpace ℝ (Fin (k + l)),
      MDifferentiableWithinAt (I.prod I) I Prod.fst Set.univ
        (x.extension (TauCeti.simplexMapAmbient f t),
          y.extension (TauCeti.simplexMapAmbient g t)) := by
    intro t
    exact (contMDiffWithinAt_fst (n := ∞)).mdifferentiableWithinAt (by simp)
  have hsnd : ∀ t : EuclideanSpace ℝ (Fin (k + l)),
      MDifferentiableWithinAt (I.prod I) I Prod.snd Set.univ
        (x.extension (TauCeti.simplexMapAmbient f t),
          y.extension (TauCeti.simplexMapAmbient g t)) := by
    intro t
    exact (contMDiffWithinAt_snd (n := ∞)).mdifferentiableWithinAt (by simp)
  have hA : ∀ t ∈ TauCeti.fullSimplex (k + l), i < k →
      (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
        (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
          y.extension (TauCeti.simplexMapAmbient g t)))
        (TauCeti.fullSimplex (k + l))
        (TauCeti.mpullback (I.prod I) I Prod.fst alpha.val.val)) t = 0 := by
    intro t ht hiklt
    have hcomp : (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) I
          (fun t => x.extension (TauCeti.simplexMapAmbient f t))
          (TauCeti.fullSimplex (k + l)) alpha.val.val) t =
        (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
          (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
            y.extension (TauCeti.simplexMapAmbient g t)))
          (TauCeti.fullSimplex (k + l))
          (TauCeti.mpullback (I.prod I) I Prod.fst alpha.val.val)) t := by
      have h := TauCeti.mpullbackWithin_comp_at (hPdiff t ht) (hfst t)
        (Set.mapsTo_univ _ _) ((TauCeti.uniqueDiffOn_fullSimplex (k + l) t ht).uniqueMDiffWithinAt) alpha.val.val
      rw [TauCeti.mpullbackWithin_univ] at h
      exact h
    have hSA : (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) I
          (fun t => x.extension (TauCeti.simplexMapAmbient f t))
          (TauCeti.fullSimplex (k + l)) alpha.val.val) t =
        ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin i)) I x.extension
          (TauCeti.fullSimplex i) alpha.val.val (TauCeti.simplexMapAmbient f t)).compContinuousLinearMap
          (TauCeti.simplexMapAmbient f).contLinear) := by
      exact TauCeti.mpullbackWithin_comp_simplexMapAmbient f ht (hExtx t ht) alpha.val.val
    have hzero : ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin i)) I x.extension
          (TauCeti.fullSimplex i) alpha.val.val (TauCeti.simplexMapAmbient f t)).compContinuousLinearMap
          (TauCeti.simplexMapAmbient f).contLinear) = 0 := by
      apply ContinuousAlternatingMap.compContinuousLinearMap_eq_zero_of_finrank_range_lt
      have hle : Module.finrank ℝ
            (LinearMap.range ((TauCeti.simplexMapAmbient f).contLinear :
              EuclideanSpace ℝ (Fin (k + l)) →ₗ[ℝ] EuclideanSpace ℝ (Fin i))) ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin i)) :=
        Submodule.finrank_le _
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin i)) = i := by simp
      calc Module.finrank ℝ
              (LinearMap.range ((TauCeti.simplexMapAmbient f).contLinear :
                EuclideanSpace ℝ (Fin (k + l)) →ₗ[ℝ] EuclideanSpace ℝ (Fin i)))
          ≤ i := by omega
        _ < Fintype.card (Fin k) := by simp [hiklt]
    exact hcomp.symm.trans (hSA.trans hzero)
  have hB : ∀ t ∈ TauCeti.fullSimplex (k + l), j < l →
      (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
        (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
          y.extension (TauCeti.simplexMapAmbient g t)))
        (TauCeti.fullSimplex (k + l))
        (TauCeti.mpullback (I.prod I) I Prod.snd beta.val.val)) t = 0 := by
    intro t ht hjlt
    have hcomp : (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) I
          (fun t => y.extension (TauCeti.simplexMapAmbient g t))
          (TauCeti.fullSimplex (k + l)) beta.val.val) t =
        (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
          (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
            y.extension (TauCeti.simplexMapAmbient g t)))
          (TauCeti.fullSimplex (k + l))
          (TauCeti.mpullback (I.prod I) I Prod.snd beta.val.val)) t := by
      have h := TauCeti.mpullbackWithin_comp_at (hPdiff t ht) (hsnd t)
        (Set.mapsTo_univ _ _) ((TauCeti.uniqueDiffOn_fullSimplex (k + l) t ht).uniqueMDiffWithinAt) beta.val.val
      rw [TauCeti.mpullbackWithin_univ] at h
      exact h
    have hSA : (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) I
          (fun t => y.extension (TauCeti.simplexMapAmbient g t))
          (TauCeti.fullSimplex (k + l)) beta.val.val) t =
        ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I y.extension
          (TauCeti.fullSimplex j) beta.val.val (TauCeti.simplexMapAmbient g t)).compContinuousLinearMap
          (TauCeti.simplexMapAmbient g).contLinear) := by
      exact TauCeti.mpullbackWithin_comp_simplexMapAmbient g ht (hExty t ht) beta.val.val
    have hzero : ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I y.extension
          (TauCeti.fullSimplex j) beta.val.val (TauCeti.simplexMapAmbient g t)).compContinuousLinearMap
          (TauCeti.simplexMapAmbient g).contLinear) = 0 := by
      apply ContinuousAlternatingMap.compContinuousLinearMap_eq_zero_of_finrank_range_lt
      have hle : Module.finrank ℝ
            (LinearMap.range ((TauCeti.simplexMapAmbient g).contLinear :
              EuclideanSpace ℝ (Fin (k + l)) →ₗ[ℝ] EuclideanSpace ℝ (Fin j))) ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin j)) :=
        Submodule.finrank_le _
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin j)) = j := by simp
      calc Module.finrank ℝ
              (LinearMap.range ((TauCeti.simplexMapAmbient g).contLinear :
                EuclideanSpace ℝ (Fin (k + l)) →ₗ[ℝ] EuclideanSpace ℝ (Fin j)))
          ≤ j := by omega
        _ < Fintype.card (Fin l) := by simp [hjlt]
    exact hcomp.symm.trans (hSA.trans hzero)
  have homR : om.val.val =
      TauCeti.RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (TauCeti.mpullback (I.prod I) I Prod.fst alpha.val.val)
        (TauCeti.mpullback (I.prod I) I Prod.snd beta.val.val) := by
    have h := congrArg Subtype.val homw
    simpa only [TauCeti.SmoothForm.coe_wedgeWith, TauCeti.SmoothForm.coe_mpullback] using h
  have hwedge : TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
        (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
          y.extension (TauCeti.simplexMapAmbient g t)))
        (TauCeti.fullSimplex (k + l)) om.val.val =
      TauCeti.RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
          (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
            y.extension (TauCeti.simplexMapAmbient g t)))
          (TauCeti.fullSimplex (k + l))
          (TauCeti.mpullback (I.prod I) I Prod.fst alpha.val.val))
        (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
          (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
            y.extension (TauCeti.simplexMapAmbient g t)))
          (TauCeti.fullSimplex (k + l))
          (TauCeti.mpullback (I.prod I) I Prod.snd beta.val.val)) := by
    rw [homR]
    exact TauCeti.mpullbackWithin_wedgeWith _ _ _ _ _
  have hz : ∀ t ∈ TauCeti.fullSimplex (k + l),
      (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
        (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
          y.extension (TauCeti.simplexMapAmbient g t)))
        (TauCeti.fullSimplex (k + l)) om.val.val) t
        (fun i => EuclideanSpace.single i 1) = 0 := by
    intro t ht
    have htEq : (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
          (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
            y.extension (TauCeti.simplexMapAmbient g t)))
          (TauCeti.fullSimplex (k + l)) om.val.val) t =
        TauCeti.RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
            (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
              y.extension (TauCeti.simplexMapAmbient g t)))
            (TauCeti.fullSimplex (k + l))
            (TauCeti.mpullback (I.prod I) I Prod.fst alpha.val.val))
          (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
            (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
              y.extension (TauCeti.simplexMapAmbient g t)))
            (TauCeti.fullSimplex (k + l))
            (TauCeti.mpullback (I.prod I) I Prod.snd beta.val.val)) t :=
      congrFun hwedge t
    rw [htEq, TauCeti.RoughForm.wedgeWith_apply']
    by_cases hlt : i < k
    · rw [hA t ht hlt, ContinuousAlternatingMap.pairedWedge_zero_left]
      rfl
    · have hjlt : j < l := by omega
      rw [hB t ht hjlt, ContinuousAlternatingMap.pairedWedge_zero_right]
      rfl
  rw [σ.integral_eq_setIntegral_mpullbackWithin
    (g := fun t => (x.extension (TauCeti.simplexMapAmbient f t),
      y.extension (TauCeti.simplexMapAmbient g t))) om.val.val (fun z => hσ z)]
  rw [MeasureTheory.setIntegral_congr_fun
    (TauCeti.isClosed_fullSimplex (k + l)).measurableSet (fun t ht => hz t ht)]
  simp

end HodgeAtoms
