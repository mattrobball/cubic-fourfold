module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.gysin_pullback_general
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.cap_base_change
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.Complex.Immersion
import TauCeti.Geometry.Manifold.Immersion.Differential
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ImmersionDiff

public section

open CategoryTheory AlgebraicTopology.Singular Manifold MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Hc(" X "," j ")" =>
  (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j)
local notation "pull(" f "," j ")" =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f j)
local notation "cap(" X "," p "," q "," n "," h ")" =>
  (TopCat.singularCap X ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom p q n h)

-- B0
theorem gysin_congr {d x : ℕ} {D X : Type} [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {i i' : ChartedSpace (Fin d → ℝ) D} {l l' : ChartedSpace (Fin x → ℝ) X}
    (hi : i = i') (hl : l = l')
    {o : letI := i; TauCeti.HomologicalOrientation D (Fin d → ℝ) d}
    {o' : letI := i'; TauCeti.HomologicalOrientation D (Fin d → ℝ) d}
    {q : letI := l; TauCeti.HomologicalOrientation X (Fin x → ℝ) x}
    {q' : letI := l'; TauCeti.HomologicalOrientation X (Fin x → ℝ) x}
    (ho : HEq o o') (hq : HEq q q') (j : TopCat.of D ⟶ TopCat.of X) (m t : ℕ)
    (hs : m + x = t + d) :
    @bettiOrientedGysinPushforward ℂ _ d x D X _ _ i _ _ _ l _ o q j m t hs =
      @bettiOrientedGysinPushforward ℂ _ d x D X _ _ i' _ _ _ l' _ o' q' j m t hs := by
  subst hi hl
  obtain rfl := eq_of_heq ho
  obtain rfl := eq_of_heq hq
  rfl

theorem mapQ_bijective_congr {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {S S' : Submodule ℂ V} {T T' : Submodule ℂ W} (f : V →ₗ[ℂ] W)
    (hS : S = S') (hT : T = T')
    (h : ∃ hc : S ≤ T.comap f, Function.Bijective (S.mapQ T f hc)) :
    ∃ hc : S' ≤ T'.comap f, Function.Bijective (S'.mapQ T' f hc) := by
  subst hS hT
  exact h

-- B1
theorem singularCohomologyMap_gysin_of_transverse_dim (cP cD k cX cY : ℕ) (hk : 0 < k)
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
    (hf : ContMDiff 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cY → ℂ) ω f)
    (hb : IsSmoothEmbedding 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cX → ℂ) ω b)
    (hj : IsSmoothEmbedding 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin cY → ℂ) ω j)
    (hcomm : ∀ p, f (b p) = j (a p)) (hexact : Set.range b = f ⁻¹' Set.range j)
    (hNormal : ∀ p : P, ∃ hcarry :
        LinearMap.range (mfderiv 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cX → ℂ) b p).toLinearMap ≤
          (LinearMap.range (mfderiv 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin cY → ℂ) j (a p)).toLinearMap).comap
            (mfderiv 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cY → ℂ) f (b p)).toLinearMap,
        Function.Bijective
          ((LinearMap.range (mfderiv 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cX → ℂ) b p).toLinearMap).mapQ
            (LinearMap.range (mfderiv 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin cY → ℂ) j (a p)).toLinearMap)
            (mfderiv 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cY → ℂ) f (b p)).toLinearMap hcarry))
    (t : ℕ) (ht : 0 + 2 * k = t)
    (hs : 0 + 2 * cY = t + 2 * cD) (hs' : 0 + 2 * cX = t + 2 * cP) :
    letI := complexChartRealCharts cP P
    letI := complexChartRealCharts cD D
    letI := complexChartRealCharts cX X
    letI := complexChartRealCharts cY Y
    (pull(TopCat.ofHom f, t)).hom
        (bettiOrientedGysinPushforward ℂ (2 * cD) (2 * cY) D Y
          (complexChartTauOrientationData cD D) (complexChartTauOrientationData cY Y)
          (TopCat.ofHom j) 0 t hs ((TopCat.of D).singularCohomologyZeroOne (k := ℂ))) =
      bettiOrientedGysinPushforward ℂ (2 * cP) (2 * cX) P X
        (complexChartTauOrientationData cP P) (complexChartTauOrientationData cX X)
        (TopCat.ofHom b) 0 t hs' ((TopCat.of P).singularCohomologyZeroOne (k := ℂ)) := by
  subst hX hY ht
  letI := complexChartRealCharts cP P
  letI := complexChartRealCharts cD D
  letI := complexChartRealCharts (k + cP) X
  letI := complexChartRealCharts (k + cD) Y
  have hreal : ∀ {c c' : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
      [ChartedSpace (Fin c → ℂ) M] [ChartedSpace (Fin c' → ℂ) N]
      [IsManifold 𝓘(ℂ, Fin c → ℂ) ω M] [IsManifold 𝓘(ℂ, Fin c' → ℂ) ω N] {g : M → N},
      IsSmoothEmbedding 𝓘(ℂ, Fin c → ℂ) 𝓘(ℂ, Fin c' → ℂ) ω g →
      IsSmoothEmbedding 𝓘(ℝ, Fin c → ℂ) 𝓘(ℝ, Fin c' → ℂ) ∞ g := by
    intro c c' M N _ _ _ _ _ _ g hg
    have h1 := ((TauCeti.isSmoothEmbedding_iff_isSmoothEmbedding_restrictScalars_and_mdifferentiable
      (by simp)).mp hg).1
    simp only [modelWithCornersSelf_restrictScalars] at h1
    exact h1.of_le (by simp)
  obtain ⟨b', hb'⟩ : ∃ b' : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin cP → ℂ) 𝓘(ℝ, Fin (k + cP) → ℂ) ∞ P X,
      ⇑b' = b := ⟨.ofIsSmoothEmbedding b (hreal hb), funext fun x =>
        TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ x⟩
  obtain ⟨j', hj'⟩ : ∃ j' : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin cD → ℂ) 𝓘(ℝ, Fin (k + cD) → ℂ) ∞ D Y,
      ⇑j' = j := ⟨.ofIsSmoothEmbedding j (hreal hj), funext fun x =>
        TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ x⟩
  obtain rfl : b = ⟨b', b'.isEmbedding.continuous⟩ := ContinuousMap.ext fun x => congrFun hb'.symm x
  obtain rfl : j = ⟨j', j'.isEmbedding.continuous⟩ := ContinuousMap.ext fun x => congrFun hj'.symm x
  have key := singularCohomologyMap_gysin_of_transverse_general cP cD k hk P D X Y a b' j' f a.continuous hf
    hb.isImmersion hj.isImmersion hcomm hexact (by simp)
    (fun p => mapQ_bijective_congr _ (hb.isImmersion.tangentRange_def p (by simp)).symm
      (hj.isImmersion.tangentRange_def (a p) (by simp)).symm (hNormal p)) 0
    (Nat.zero_le _) (Nat.zero_le _) ((TopCat.of D).singularCohomologyZeroOne (k := ℂ))
  have hone := TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℂ) (TopCat.ofHom a)
  rw [gysin_congr (complexChartRealCharts_eq_choose cD D)
      (complexChartRealCharts_eq_choose (k + cD) Y)
      (complexChartTauOrientationData_heq_choose cD D)
      (complexChartTauOrientationData_heq_choose (k + cD) Y),
    gysin_congr (complexChartRealCharts_eq_choose cP P)
      (complexChartRealCharts_eq_choose (k + cP) X)
      (complexChartTauOrientationData_heq_choose cP P)
      (complexChartTauOrientationData_heq_choose (k + cP) X)]
  exact key.trans (congrArg _ hone)

-- B4
theorem gysin_baseChange_of_transverse (cP cD k cX cY : ℕ) (hk : 0 < k)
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
    (hf : ContMDiff 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cY → ℂ) ω f)
    (hb : IsSmoothEmbedding 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cX → ℂ) ω b)
    (hj : IsSmoothEmbedding 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin cY → ℂ) ω j)
    (hcomm : ∀ p, f (b p) = j (a p)) (hexact : Set.range b = f ⁻¹' Set.range j)
    (hNormal : ∀ p : P, ∃ hcarry :
        LinearMap.range (mfderiv 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cX → ℂ) b p).toLinearMap ≤
          (LinearMap.range (mfderiv 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin cY → ℂ) j (a p)).toLinearMap).comap
            (mfderiv 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cY → ℂ) f (b p)).toLinearMap,
        Function.Bijective
          ((LinearMap.range (mfderiv 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin cX → ℂ) b p).toLinearMap).mapQ
            (LinearMap.range (mfderiv 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin cY → ℂ) j (a p)).toLinearMap)
            (mfderiv 𝓘(ℂ, Fin cX → ℂ) 𝓘(ℂ, Fin cY → ℂ) f (b p)).toLinearMap hcarry))
    {m q r : ℕ} (hmr : m + r = 2 * cP) (hqr : q + r = 2 * cD)
    (hinj : Function.Injective (homologyMap ℂ r (TopCat.ofHom j)))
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
  letI := complexChartRealCharts cP P
  letI := complexChartRealCharts cD D
  letI := complexChartRealCharts cX X
  letI := complexChartRealCharts cY Y
  have key := singularCohomologyMap_gysin_of_transverse_dim cP cD k cX cY hk hX hY P D X Y a b j f
    hf hb hj hcomm hexact hNormal (2 * k) (by omega) (by omega) (by omega)
  refine bettiOrientedGysin_baseChange_of_fundamentalClass (c := k)
    (complexChartTauOrientationData cP P) (complexChartTauOrientationData cX X)
    (complexChartTauOrientationData cD D) (complexChartTauOrientationData cY Y)
    (TopCat.ofHom b) (TopCat.ofHom j) (TopCat.ofHom a) (TopCat.ofHom f)
    (by ext p; exact hcomm p) (by omega) (by omega) _
    (bettiOrientedGysin_one_cap (complexChartTauOrientationData cD D)
      (complexChartTauOrientationData cY Y) (TopCat.ofHom j) (by omega) (by omega)) ?_
    hmr hqr hinj hs hs' β
  rw [key]
  exact bettiOrientedGysin_one_cap (complexChartTauOrientationData cP P)
    (complexChartTauOrientationData cX X) (TopCat.ofHom b) (by omega) (by omega)

end HodgeAtoms
