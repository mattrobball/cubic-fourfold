module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.transverse_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.IsManifold.Basic
public section

open CategoryTheory AlgebraicTopology.Singular Manifold MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Hc(" X "," j ")" =>
  (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j)
local notation "pull(" f "," j ")" =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f j)

/-- Base change along embeddings with compatible holomorphic retractions. -/
theorem gysin_baseChange_of_retractions (cP cD k cX cY : ℕ) (hk : 0 < k)
    (hX : k + cP = cX) (hY : k + cD = cY) (P D X Y : Type)
    [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [ChartedSpace (Fin cP → ℂ) P] [IsManifold 𝓘(ℂ, Fin cP → ℂ) ω P]
    [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [ChartedSpace (Fin cD → ℂ) D] [IsManifold 𝓘(ℂ, Fin cD → ℂ) ω D]
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Fin cX → ℂ) X] [IsManifold 𝓘(ℂ, Fin cX → ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (Fin cY → ℂ) Y] [IsManifold 𝓘(ℂ, Fin cY → ℂ) ω Y]
    (a : C(P, D)) (b : C(P, X)) (j : C(D, Y)) (f : C(X, Y))
    (hf : IsSmoothEmbedding 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cY → ℂ) ω f)
    (hb : IsSmoothEmbedding 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cX → ℂ) ω b)
    (hj : IsSmoothEmbedding 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin cY → ℂ) ω j)
    (hcomm : ∀ p, f (b p) = j (a p))
    (u : C(X, P)) (v : C(Y, D))
    (hu : ContMDiff 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cP → ℂ) ω u)
    (hv : ContMDiff 𝓘(ℂ, Fin cY → ℂ) 𝓘(ℂ, Fin cD → ℂ) ω v)
    (hub : ∀ p, u (b p) = p) (hvj : ∀ d, v (j d) = d)
    (hvf : ∀ x, v (f x) = a (u x))
    {m q r : ℕ} (hmr : m + r = 2 * cP) (hqr : q + r = 2 * cD)
    (hs : m + 2 * cY = q + 2 * cX) (hs' : m + 2 * cD = q + 2 * cP) (β : Hc(TopCat.of X, m)) :
    letI := complexChartRealCharts cP P
    letI := complexChartRealCharts cD D
    letI := complexChartRealCharts cX X
    letI := complexChartRealCharts cY Y
    (pull(TopCat.ofHom j, q)).hom
        (bettiOrientedGysinPushforward ℂ (2 * cX) (2 * cY) X Y
          (complexChartTauOrientationData cX X) (complexChartTauOrientationData cY Y)
          (TopCat.ofHom f) m q hs β) =
      bettiOrientedGysinPushforward ℂ (2 * cP) (2 * cD) P D
        (complexChartTauOrientationData cP P) (complexChartTauOrientationData cD D)
        (TopCat.ofHom a) m q hs' ((pull(TopCat.ofHom b, m)).hom β) := by
  refine gysin_baseChange_of_transverse cP cD k cX cY hk hX hY P D X Y a b j f
    hf.contMDiff hb hj hcomm ?_ ?_ hmr hqr ?_ hs hs' β
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨a p, (hcomm p).symm⟩
    · rintro ⟨d, hd⟩
      refine ⟨u x, hf.isEmbedding.injective ?_⟩
      rw [hcomm, ← hvf, ← hd, hvj]
  · intro p
    have ha : ContMDiff 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cD → ℂ) ω a := by
      have he : ⇑a = v ∘ f ∘ b := funext fun z => by
        simp only [Function.comp_apply, hcomm, hvj]
      rw [he]
      exact hv.comp (hf.contMDiff.comp hb.contMDiff)
    have hn : ω ≠ (0 : WithTop ℕ∞) := by simp
    have da := ha.mdifferentiable hn
    have db := hb.contMDiff.mdifferentiable hn
    have dj := hj.contMDiff.mdifferentiable hn
    have df := hf.contMDiff.mdifferentiable hn
    have du := hu.mdifferentiable hn
    have dv := hv.mdifferentiable hn
    let B := (mfderiv 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cX → ℂ) b p).toLinearMap
    let J := (mfderiv 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin cY → ℂ) j (a p)).toLinearMap
    refine hnormal_of_retractions_linear
      (mfderiv 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cD → ℂ) a p).toLinearMap B J
      (mfderiv 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cY → ℂ) f (b p)).toLinearMap
      (mfderiv 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cP → ℂ) u (b p)).toLinearMap
      (mfderiv 𝓘(ℂ, Fin cY → ℂ) 𝓘(ℂ, Fin cD → ℂ) v (f (b p))).toLinearMap
      ?_ ?_ ?_ ?_ (hf.isImmersion.mfderiv_injective hn _) ?_
    · intro t
      have he : ⇑f ∘ ⇑b = ⇑j ∘ ⇑a := funext hcomm
      have hh := congrArg (fun g => (mfderiv 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cY → ℂ) g p t : Fin cY → ℂ)) he
      rw [mfderiv_comp _ (df _) (db _), mfderiv_comp _ (dj _) (da _)] at hh
      exact hh
    · intro t
      have he : ⇑u ∘ ⇑b = id := funext hub
      have hh := congrArg (fun g => (mfderiv 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cP → ℂ) g p t : Fin cP → ℂ)) he
      rw [mfderiv_comp _ (du _) (db _), mfderiv_id] at hh
      exact hh
    · intro t
      have he : ⇑v ∘ ⇑j = id := funext hvj
      have hh := congrArg (fun g => (mfderiv 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin cD → ℂ) g (a p) t : Fin cD → ℂ)) he
      rw [mfderiv_comp _ (dv _) (dj _), mfderiv_id] at hh
      have hpoint := congrArg (fun y : Y =>
        (mfderiv 𝓘(ℂ, Fin cY → ℂ) 𝓘(ℂ, Fin cD → ℂ) v y (J t) : Fin cD → ℂ)) (hcomm p)
      exact hpoint.trans hh
    · intro t
      have he : ⇑v ∘ ⇑f = ⇑a ∘ ⇑u := funext hvf
      have hh := congrArg (fun g => (mfderiv 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cD → ℂ) g (b p) t : Fin cD → ℂ)) he
      rw [mfderiv_comp _ (dv _) (df _), mfderiv_comp _ (da _) (du _)] at hh
      have hpoint := congrArg (fun z : P =>
        (mfderiv 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cD → ℂ) a z
          (mfderiv 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cP → ℂ) u (b p) t) : Fin cD → ℂ)) (hub p)
      exact hh.trans hpoint
    · have hiB : Function.Injective B := hb.isImmersion.mfderiv_injective hn p
      have hiJ : Function.Injective J := hj.isImmersion.mfderiv_injective hn (a p)
      have eB := B.range.finrank_quotient_add_finrank
      have eJ := J.range.finrank_quotient_add_finrank
      rw [LinearMap.finrank_range_of_inj hiB] at eB
      rw [LinearMap.finrank_range_of_inj hiJ] at eJ
      simp only [TauCeti.finrank_tangentSpace, Module.finrank_fin_fun] at eB eJ
      omega
  · let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℂ) r).obj (ModuleCat.of ℂ ℂ)
    have he : TopCat.ofHom j ≫ TopCat.ofHom v = 𝟙 _ := by ext d; exact hvj d
    have hF : F.map (TopCat.ofHom j) ≫ F.map (TopCat.ofHom v) = 𝟙 _ := by
      rw [← F.map_comp, he, F.map_id]
    have hleft : Function.LeftInverse (homologyMap ℂ r (TopCat.ofHom v))
        (homologyMap ℂ r (TopCat.ofHom j)) := fun x => by
      exact congrArg (fun g => g.hom x) hF
    exact hleft.injective

end HodgeAtoms
