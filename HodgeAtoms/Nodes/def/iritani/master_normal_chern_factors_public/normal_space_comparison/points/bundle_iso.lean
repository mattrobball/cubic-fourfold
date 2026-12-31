module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.VectorBundle.Basic

public section

open Bundle
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

/-- Linear coordinates on the ambient tangent spaces along an embedded submanifold, one system for
each chart of a vector bundle, which vanish exactly on the tangent vectors of the submanifold,
change by the coordinate changes of the bundle and are continuous, give a continuous isomorphism
from the normal bundle to the bundle. -/
theorem exists_normalSpace_iso_of_coordinates
    {E V H G M N ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℂ E H} {J : ModelWithCorners ℂ V G}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    [IsManifold J 1 N] {n : ℕ∞ω} {r : ℕ}
    (F : M → N) (f : TauCeti.SmoothEmbedding I J n M N) (hF : ⇑f = F) (hn : n ≠ 0)
    (hdim : Module.finrank ℂ (Fin r → ℂ) = Module.finrank ℂ V - Module.finrank ℂ E)
    (Z : VectorBundleCore ℂ M (Fin r → ℂ) ι)
    (c : ι → ∀ x : M, TangentSpace J (F x) →ₗ[ℂ] (Fin r → ℂ))
    (hker : ∀ i x, x ∈ Z.baseSet i → ∀ v, c i x v = 0 ↔
      ∃ u : TangentSpace I x, mfderiv I J F x u = v)
    (hchange : ∀ i j x, x ∈ Z.baseSet i → x ∈ Z.baseSet j → ∀ v,
      Z.coordChange i j x (c i x v) = c j x v)
    (hcont : ∀ i (q : TotalSpace V (F *ᵖ (TangentSpace J))), q.proj ∈ Z.baseSet i →
      ContinuousAt (fun p : TotalSpace V (F *ᵖ (TangentSpace J)) => c i p.proj p.snd) q) :
    ∃ φ : ∀ x : M, f.isImmersion.NormalSpace x hn ≃L[ℂ] Z.Fiber x,
      Continuous fun v : TotalSpace (Fin r → ℂ) (fun x => f.isImmersion.NormalSpace x hn) =>
        TotalSpace.mk' (Fin r → ℂ) v.proj (φ v.proj v.snd) := by
  subst hF
  have hiso : ∀ x : M, ∃ φ : f.isImmersion.NormalSpace x hn ≃L[ℂ] (Fin r → ℂ),
      ∀ v, φ (f.isImmersion.normalClass x hn v) = c (Z.indexAt x) x v := by
    intro x
    haveI : FiniteDimensional ℂ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℂ V)
    let g₀ : V →L[ℂ] (Fin r → ℂ) :=
      LinearMap.toContinuousLinearMap (show V →ₗ[ℂ] (Fin r → ℂ) from c (Z.indexAt x) x)
    let g : TangentSpace J (f x) →L[ℂ] (Fin r → ℂ) := g₀
    have hg : ∀ v, g v = c (Z.indexAt x) x v := fun v => rfl
    have hg0 : ∀ v, g v = 0 ↔ v ∈ f.isImmersion.tangentRange x hn := fun v => by
      rw [hg, Manifold.IsImmersion.mem_tangentRange_iff]
      exact hker _ x (Z.mem_baseSet_at x) v
    let h := f.isImmersion.normalLiftL x hn g fun v hv => (hg0 v).mpr hv
    have hh : ∀ v, h (f.isImmersion.normalClass x hn v) = g v :=
      f.isImmersion.normalLiftL_normalClass x hn g fun v hv => (hg0 v).mpr hv
    have hinj : Function.Injective h.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      obtain ⟨v, rfl⟩ := f.isImmersion.normalClass_surjective x hn w
      exact (f.isImmersion.normalClass_eq_zero_iff x hn v).mpr ((hg0 v).mp ((hh v).symm.trans hw))
    haveI : FiniteDimensional ℂ (f.isImmersion.NormalSpace x hn) :=
      Module.Finite.of_surjective (f.isImmersion.normalClass x hn)
        (f.isImmersion.normalClass_surjective x hn)
    have hfr : Module.finrank ℂ (f.isImmersion.NormalSpace x hn) =
        Module.finrank ℂ (Fin r → ℂ) :=
      (f.isImmersion.finrank_normalSpace x hn).trans hdim.symm
    have hsurj : Function.Surjective h.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj
    have hgsurj : Function.Surjective g₀.toLinearMap := by
      intro y
      obtain ⟨w, hw⟩ := hsurj y
      obtain ⟨v, rfl⟩ := f.isImmersion.normalClass_surjective x hn w
      exact ⟨v, (hh v).symm.trans hw⟩
    obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective g₀.toLinearMap
      (LinearMap.range_eq_top.mpr hgsurj)
    let s₀ : (Fin r → ℂ) →L[ℂ] V := LinearMap.toContinuousLinearMap σ
    let s : (Fin r → ℂ) →L[ℂ] TangentSpace J (f x) := s₀
    let k : (Fin r → ℂ) →L[ℂ] f.isImmersion.NormalSpace x hn :=
      (f.isImmersion.normalClassL x hn).comp s
    have hk : ∀ y, h (k y) = y := fun y => by
      have h1 : k y = f.isImmersion.normalClass x hn (s y) :=
        f.isImmersion.normalClassL_apply x hn (s y)
      rw [h1, hh]
      exact LinearMap.congr_fun hσ y
    refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap h k (ContinuousLinearMap.ext hk)
      (ContinuousLinearMap.ext fun w => hinj (hk (h w))), fun v => ?_⟩
    exact (hh v).trans (hg v)
  choose φ hφ using hiso
  refine ⟨φ, ?_⟩
  refine (f.continuous_normalBundle_iff hn).mpr (Continuous.congr
    (f := fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) =>
      (TotalSpace.mk' (Fin r → ℂ) p.proj (c (Z.indexAt p.proj) p.proj p.snd) :
        TotalSpace (Fin r → ℂ) Z.Fiber)) ?_ fun p => ?_)
  swap
  · rw [Function.comp_apply, f.normalQuotientMap_apply hn p]
    exact (congrArg (TotalSpace.mk' (Fin r → ℂ) p.proj) (hφ p.proj p.snd)).symm
  rw [continuous_iff_continuousAt]
  intro q
  have hproj : Continuous (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) => p.proj) :=
    Pullback.continuous_proj V (TangentSpace J) (f : M → N)
  let i := Z.indexAt q.proj
  have hq : q.proj ∈ Z.baseSet i := Z.mem_baseSet_at q.proj
  refine (Z.localTriv i).continuousAt_of_comp_left hproj.continuousAt hq ?_
  refine (hproj.continuousAt.prodMk (hcont i q hq)).congr ?_
  filter_upwards [((Z.isOpen_baseSet i).preimage hproj).mem_nhds hq] with p hp
  refine Eq.symm ((Z.localTriv_apply _).trans ?_)
  exact congrArg (Prod.mk p.proj) (hchange _ i p.proj (Z.mem_baseSet_at p.proj) hp p.snd)

end HodgeAtoms
