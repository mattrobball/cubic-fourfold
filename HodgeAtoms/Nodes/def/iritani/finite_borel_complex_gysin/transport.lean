module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.gysin_pullback_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion

public section

open CategoryTheory Manifold Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The Betti oriented Gysin pushforward does not depend on the presentation of the
target dimension: transporting the target dimension index and a heterogeneously equal
target orientation leaves the pushforward unchanged. -/
theorem bettiOrientedGysinPushforward_cast_yDim
    {D Y : Type} [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {nD j₁ j₂ : ℕ} [ChartedSpace (Fin nD → ℝ) D]
    [instY₁ : ChartedSpace (Fin (2 * j₁) → ℝ) Y] [instY₂ : ChartedSpace (Fin (2 * j₂) → ℝ) Y]
    (oD : TauCeti.HomologicalOrientation D (Fin nD → ℝ) nD)
    (o₁ : TauCeti.HomologicalOrientation Y (Fin (2 * j₁) → ℝ) (2 * j₁))
    (o₂ : TauCeti.HomologicalOrientation Y (Fin (2 * j₂) → ℝ) (2 * j₂))
    (hj : j₁ = j₂) (hin : HEq instY₁ instY₂) (ho : HEq o₁ o₂)
    (f : TopCat.of D ⟶ TopCat.of Y) {m t : ℕ} (h₁ : m + 2 * j₁ = t + nD)
    (h₂ : m + 2 * j₂ = t + nD)
    (α : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) :
    bettiOrientedGysinPushforward ℂ nD (2 * j₁) D Y oD o₁ f m t h₁ α =
      bettiOrientedGysinPushforward ℂ nD (2 * j₂) D Y oD o₂ f m t h₂ α := by
  subst hj
  obtain rfl : instY₁ = instY₂ := eq_of_heq hin
  obtain rfl : o₁ = o₂ := eq_of_heq ho
  rfl

/-- The complex-chart orientations at two equal dimensions are heterogeneously equal
when the complex chart structures are heterogeneously equal. -/
theorem heq_complexChartTauOrientation_choose_cast
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {j₁ j₂ : ℕ} [inst₁ : ChartedSpace (Fin j₁ → ℂ) Y] [inst₂ : ChartedSpace (Fin j₂ → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin j₁ → ℂ) ω Y] [IsManifold 𝓘(ℂ, Fin j₂ → ℂ) ω Y]
    (hj : j₁ = j₂) (hchart : HEq inst₁ inst₂) :
    HEq (complexChartTauOrientation j₁ Y).choose_spec.choose
      (complexChartTauOrientation j₂ Y).choose_spec.choose := by
  subst hj
  obtain rfl : inst₁ = inst₂ := eq_of_heq hchart
  exact HEq.rfl

/-- Transport of the Betti oriented Gysin pushforward across finite Borel stages:
pulling back along the finite-model inclusion in the target of the stage-`t` Gysin
pushforward equals the stage-`s` Gysin pushforward of the pullback along the inclusion
in the source. The stage maps are assumed to be smooth embeddings (bundled, with the
stage map as underlying function), holomorphic immersions, the inclusion in the target
is holomorphic, the square commutes and is exact on ranges, and the normal-space
isomorphism for the inclusion holds. -/
theorem bettiOrientedGysinPullback_finiteModelInclusion
    {D Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {d e s t : ℕ} (hde : d < e) (hst : s ≤ t)
    [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin e → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (y : D), f (t • y) = t • f y)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y e)
    (hfEmb : ∀ n, letI := (hD n).choose_spec.choose_spec.choose
      letI := (hY n).choose_spec.choose_spec.choose
      TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin (e + n) → ℂ) ∞
        (borelApproximation D n) (borelApproximation Y n))
    (hfEmbMap : ∀ n x, hfEmb n x = borelApproximationMap f hf n x)
    (hfImm : ∀ n, letI := (hD n).choose_spec.choose_spec.choose
      letI := cast (congrArg (fun m => ChartedSpace (Fin m → ℂ) (borelApproximation Y n))
        (show e + n = (e - d) + (d + n) by omega)) (hY n).choose_spec.choose_spec.choose
      Manifold.IsImmersion 𝓘(ℂ, Fin (d + n) → ℂ)
        𝓘(ℂ, Fin ((e - d) + (d + n)) → ℂ) ω (borelApproximationMap f hf n))
    (hinclDiff : ∀ {s t : ℕ} (hst : s ≤ t),
      letI := (hY s).choose_spec.choose_spec.choose
      letI := (hY t).choose_spec.choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose_spec.1
      letI := (hY t).choose_spec.choose_spec.choose_spec.1
      ContMDiff 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ) ω
        (finiteModelInclusion Y s t hst))
    (hcomm : ∀ x : borelApproximation D s,
      finiteModelInclusion Y s t hst (borelApproximationMap f hf s x) =
        borelApproximationMap f hf t (finiteModelInclusion D s t hst x))
    (hexact : Set.range (borelApproximationMap f hf s) =
      (finiteModelInclusion Y s t hst) ⁻¹' Set.range (borelApproximationMap f hf t))
    (hNormal : letI := (hD s).choose_spec.choose_spec.choose
      letI := (hD t).choose_spec.choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose
      letI := (hY t).choose_spec.choose_spec.choose
      letI := cast (congrArg (fun n => ChartedSpace (Fin n → ℂ) (borelApproximation Y s))
        (show e + s = (e - d) + (d + s) by omega)) inferInstance
      letI := cast (congrArg (fun n => ChartedSpace (Fin n → ℂ) (borelApproximation Y t))
        (show e + t = (e - d) + (d + t) by omega)) inferInstance
      ∀ p : borelApproximation D s, ∃ hcarry :
      ((hfImm s).tangentRange p (by simp)) ≤
        ((hfImm t).tangentRange (finiteModelInclusion D s t hst p) (by simp)).comap
          (mfderiv 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) 𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ)
            ⇑(finiteModelInclusion Y s t hst) (borelApproximationMap f hf s p)).toLinearMap,
      Function.Bijective (((hfImm s).tangentRange p (by simp)).mapQ
        ((hfImm t).tangentRange (finiteModelInclusion D s t hst p) (by simp))
        (mfderiv 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) 𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ)
          ⇑(finiteModelInclusion Y s t hst) (borelApproximationMap f hf s p)).toLinearMap hcarry))
    {m : ℕ} (hmS : m ≤ 2 * (d + s)) (hmT : m ≤ 2 * (d + t))
    (α : (TopCat.of (borelApproximation D t)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) m) :
    letI := (hD s).choose
    letI := (hD s).choose_spec.choose
    letI := (hD s).choose_spec.choose_spec.choose
    letI := (hD s).choose_spec.choose_spec.choose_spec.1
    letI := (hD t).choose
    letI := (hD t).choose_spec.choose
    letI := (hD t).choose_spec.choose_spec.choose
    letI := (hD t).choose_spec.choose_spec.choose_spec.1
    letI := (hY s).choose
    letI := (hY s).choose_spec.choose
    letI := (hY s).choose_spec.choose_spec.choose
    letI := (hY s).choose_spec.choose_spec.choose_spec.1
    letI := (hY t).choose
    letI := (hY t).choose_spec.choose
    letI := (hY t).choose_spec.choose_spec.choose
    letI := (hY t).choose_spec.choose_spec.choose_spec.1
    letI := (complexChartTauOrientation (d + s) (borelApproximation D s)).choose
    letI := (complexChartTauOrientation (d + t) (borelApproximation D t)).choose
    letI := (complexChartTauOrientation (e + s) (borelApproximation Y s)).choose
    letI := (complexChartTauOrientation (e + t) (borelApproximation Y t)).choose
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Y s t hst) (m + 2 * (e - d))).hom
        (bettiOrientedGysinPushforward ℂ (2 * (d + t)) (2 * (e + t)) _ _
          (complexChartTauOrientation (d + t) (borelApproximation D t)).choose_spec.choose
          (complexChartTauOrientation (e + t) (borelApproximation Y t)).choose_spec.choose
          (borelApproximationMap f hf t) m (m + 2 * (e - d)) (by omega) α) =
      bettiOrientedGysinPushforward ℂ (2 * (d + s)) (2 * (e + s)) _ _
        (complexChartTauOrientation (d + s) (borelApproximation D s)).choose_spec.choose
        (complexChartTauOrientation (e + s) (borelApproximation Y s)).choose_spec.choose
        (borelApproximationMap f hf s) m (m + 2 * (e - d)) (by omega)
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (finiteModelInclusion D s t hst) m).hom α) := by
  have hk : 0 < e - d := by omega
  letI := (hD s).choose
  letI := (hD s).choose_spec.choose
  letI := (hD s).choose_spec.choose_spec.choose
  letI := (hD s).choose_spec.choose_spec.choose_spec.1
  letI := (hD t).choose
  letI := (hD t).choose_spec.choose
  letI := (hD t).choose_spec.choose_spec.choose
  letI := (hD t).choose_spec.choose_spec.choose_spec.1
  letI := (hY s).choose
  letI := (hY s).choose_spec.choose
  letI := (hY s).choose_spec.choose_spec.choose
  letI := (hY s).choose_spec.choose_spec.choose_spec.1
  letI := (hY t).choose
  letI := (hY t).choose_spec.choose
  letI := (hY t).choose_spec.choose_spec.choose
  letI := (hY t).choose_spec.choose_spec.choose_spec.1
  letI := (complexChartTauOrientation (d + s) (borelApproximation D s)).choose
  letI := (complexChartTauOrientation (d + t) (borelApproximation D t)).choose
  letI := (complexChartTauOrientation (e + s) (borelApproximation Y s)).choose
  letI := (complexChartTauOrientation (e + t) (borelApproximation Y t)).choose
  letI : ChartedSpace (Fin ((e - d) + (d + s)) → ℂ) (borelApproximation Y s) :=
    cast (congrArg (fun n => ChartedSpace (Fin n → ℂ) (borelApproximation Y s))
      (show e + s = (e - d) + (d + s) by omega)) inferInstance
  letI : ChartedSpace (Fin ((e - d) + (d + t)) → ℂ) (borelApproximation Y t) :=
    cast (congrArg (fun n => ChartedSpace (Fin n → ℂ) (borelApproximation Y t))
      (show e + t = (e - d) + (d + t) by omega)) inferInstance
  have eIsManS : IsManifold 𝓘(ℂ, Fin (e + s) → ℂ) ω (borelApproximation Y s) =
      IsManifold 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) ω (borelApproximation Y s) := by
    congr 1
    all_goals
      first
        | exact cast_heq _ _
        | exact (cast_heq _ _).symm
        | (rw [show e + s = (e - d) + (d + s) by omega])
        | (rw [show e + t = (e - d) + (d + t) by omega])
        | (congr 1; exact congrArg Fin (show e + s = (e - d) + (d + s) by omega))
        | (congr 1; exact congrArg (fun n => Fin n → ℂ) (show e + s = (e - d) + (d + s) by omega))
        | exact congrArg (fun n => Fin n → ℂ) (show e + s = (e - d) + (d + s) by omega)
        | exact HEq.rfl
  haveI : IsManifold 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) ω (borelApproximation Y s) :=
    Eq.mp eIsManS inferInstance
  have eIsManT : IsManifold 𝓘(ℂ, Fin (e + t) → ℂ) ω (borelApproximation Y t) =
      IsManifold 𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ) ω (borelApproximation Y t) := by
    congr 1
    all_goals
      first
        | exact cast_heq _ _
        | exact (cast_heq _ _).symm
        | (rw [show e + t = (e - d) + (d + t) by omega])
        | (congr 1; exact congrArg Fin (show e + t = (e - d) + (d + t) by omega))
        | (congr 1; exact congrArg (fun n => Fin n → ℂ) (show e + t = (e - d) + (d + t) by omega))
        | exact congrArg (fun n => Fin n → ℂ) (show e + t = (e - d) + (d + t) by omega)
        | exact HEq.rfl
  haveI : IsManifold 𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ) ω (borelApproximation Y t) :=
    Eq.mp eIsManT inferInstance
  letI : ChartedSpace (Fin (2 * ((e - d) + (d + s))) → ℝ) (borelApproximation Y s) :=
    (complexChartTauOrientation ((e - d) + (d + s)) (borelApproximation Y s)).choose
  letI : ChartedSpace (Fin (2 * ((e - d) + (d + t))) → ℝ) (borelApproximation Y t) :=
    (complexChartTauOrientation ((e - d) + (d + t)) (borelApproximation Y t)).choose
  have hb : Manifold.IsImmersion 𝓘(ℂ, Fin (d + s) → ℂ)
      𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) ω (hfEmb s) := by
    rw [show (hfEmb s : borelApproximation D s → borelApproximation Y s) =
      borelApproximationMap f hf s from funext (hfEmbMap s)]
    exact hfImm s
  have hj : Manifold.IsImmersion 𝓘(ℂ, Fin (d + t) → ℂ)
      𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ) ω (hfEmb t) := by
    rw [show (hfEmb t : borelApproximation D t → borelApproximation Y t) =
      borelApproximationMap f hf t from funext (hfEmbMap t)]
    exact hfImm t
  have hinclDiff' : ContMDiff 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ)
      𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ) ω (finiteModelInclusion Y s t hst) := by
    have eCD : ContMDiff 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ) ω
        (finiteModelInclusion Y s t hst) =
        ContMDiff 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ)
          𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ) ω (finiteModelInclusion Y s t hst) := by
      simp only [show e + s = (e - d) + (d + s) by omega,
        show e + t = (e - d) + (d + t) by omega] <;> congr 1
      all_goals
        first
          | exact cast_heq _ _
          | exact (cast_heq _ _).symm
          | (rw [show e + s = (e - d) + (d + s) by omega])
          | (rw [show e + t = (e - d) + (d + t) by omega])
          | exact congrArg Fin (show e + s = (e - d) + (d + s) by omega)
          | exact congrArg Fin (show e + t = (e - d) + (d + t) by omega)
          | (congr 1; exact congrArg Fin (show e + s = (e - d) + (d + s) by omega))
          | (congr 1; exact congrArg Fin (show e + t = (e - d) + (d + t) by omega))
          | (congr 1; exact congrArg (fun n => Fin n → ℂ) (show e + s = (e - d) + (d + s) by omega))
          | (congr 1; exact congrArg (fun n => Fin n → ℂ) (show e + t = (e - d) + (d + t) by omega))
          | exact HEq.rfl
    exact Eq.mp eCD (hinclDiff hst)
  have hcommTop : ∀ x : borelApproximation D s,
      finiteModelInclusion Y s t hst ((hfEmb s) x) =
        (hfEmb t) (finiteModelInclusion D s t hst x) := by
    intro x
    rw [hfEmbMap s x, hfEmbMap t]
    exact hcomm x
  have hexact' : Set.range (hfEmb s) =
      (finiteModelInclusion Y s t hst) ⁻¹' Set.range (hfEmb t) := by
    have e1 : ⇑(hfEmb s) = borelApproximationMap f hf s := funext (hfEmbMap s)
    have e2 : ⇑(hfEmb t) = borelApproximationMap f hf t := funext (hfEmbMap t)
    rw [e1, e2, hexact]
  have hNormal' : ∀ p : borelApproximation D s, ∃ hcarry :
      hb.tangentRange p (by simp) ≤
        (hj.tangentRange (finiteModelInclusion D s t hst p) (by simp)).comap
          (mfderiv 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) 𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ)
            ⇑(finiteModelInclusion Y s t hst) ((hfEmb s) p)).toLinearMap,
      Function.Bijective ((hb.tangentRange p (by simp)).mapQ
        (hj.tangentRange (finiteModelInclusion D s t hst p) (by simp))
        (mfderiv 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) 𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ)
          ⇑(finiteModelInclusion Y s t hst) ((hfEmb s) p)).toLinearMap hcarry) := by
    intro p
    obtain ⟨hcarry, hbij⟩ := hNormal p
    have etanS : hb.tangentRange p (by simp) = (hfImm s).tangentRange p (by simp) := by
      unfold Manifold.IsImmersion.tangentRange
      rw [funext (hfEmbMap s)]
    have etanT : hj.tangentRange (finiteModelInclusion D s t hst p) (by simp) =
        (hfImm t).tangentRange (finiteModelInclusion D s t hst p) (by simp) := by
      unfold Manifold.IsImmersion.tangentRange
      rw [funext (hfEmbMap t)]
    rw [etanS, etanT, hfEmbMap s p]
    exact ⟨hcarry, hbij⟩
  have hstageS : borelApproximationMap f hf s =
      TopCat.ofHom ⟨⇑(hfEmb s), (hfEmb s).isEmbedding.continuous⟩ := by
    ext x
    exact (hfEmbMap s x).symm
  have hstageT : borelApproximationMap f hf t =
      TopCat.ofHom ⟨⇑(hfEmb t), (hfEmb t).isEmbedding.continuous⟩ := by
    ext x
    exact (hfEmbMap t x).symm
  rw [hstageT, hstageS]
  have hChartHEq : ∀ {n p : ℕ} (h : n = p) (Y' : Type) [TopologicalSpace Y'] [T2Space Y']
      [CompactSpace Y'] [instn : ChartedSpace (Fin n → ℂ) Y'] [instp : ChartedSpace (Fin p → ℂ) Y']
      [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y'] [IsManifold 𝓘(ℂ, Fin p → ℂ) ω Y'],
      HEq instn instp →
      HEq (complexChartTauOrientation n Y').choose (complexChartTauOrientation p Y').choose := by
    intro n p h Y' _ _ _ instn instp _ _ hchart
    subst h
    obtain rfl := eq_of_heq hchart
    exact HEq.rfl
  let hfEmbS' : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (d + s) → ℂ)
      𝓘(ℝ, Fin ((e - d) + (d + s)) → ℂ) ∞ (borelApproximation D s) (borelApproximation Y s) := {
    toContMDiffMap := ⟨⇑(hfEmb s), by
      have eCD : ContMDiff 𝓘(ℝ, Fin (d + s) → ℂ) 𝓘(ℝ, Fin (e + s) → ℂ) ∞ ⇑(hfEmb s) =
          ContMDiff 𝓘(ℝ, Fin (d + s) → ℂ) 𝓘(ℝ, Fin ((e - d) + (d + s)) → ℂ) ∞ ⇑(hfEmb s) := by
        congr 1
        all_goals
          first
            | exact cast_heq _ _
            | exact (cast_heq _ _).symm
            | (rw [show e + s = (e - d) + (d + s) by omega])
            | (congr 1; exact congrArg Fin (show e + s = (e - d) + (d + s) by omega))
            | (congr 1; exact congrArg (fun n => Fin n → ℂ) (show e + s = (e - d) + (d + s) by omega))
            | exact HEq.rfl
            | rfl
      exact Eq.mp eCD (hfEmb s).toContMDiffMap.2⟩
    isSmoothEmbedding_toFun := by
      have eEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (d + s) → ℂ) 𝓘(ℝ, Fin (e + s) → ℂ) ∞
            ⇑(hfEmb s) =
          Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (d + s) → ℂ) 𝓘(ℝ, Fin ((e - d) + (d + s)) → ℂ) ∞
            ⇑(hfEmb s) := by
        congr 1
        all_goals
          first
            | exact cast_heq _ _
            | exact (cast_heq _ _).symm
            | (rw [show e + s = (e - d) + (d + s) by omega])
            | (congr 1; exact congrArg Fin (show e + s = (e - d) + (d + s) by omega))
            | (congr 1; exact congrArg (fun n => Fin n → ℂ) (show e + s = (e - d) + (d + s) by omega))
            | exact HEq.rfl
            | rfl
      exact Eq.mp eEmb (hfEmb s).isSmoothEmbedding_toFun }
  let hfEmbT' : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (d + t) → ℂ)
      𝓘(ℝ, Fin ((e - d) + (d + t)) → ℂ) ∞ (borelApproximation D t) (borelApproximation Y t) := {
    toContMDiffMap := ⟨⇑(hfEmb t), by
      have eCD : ContMDiff 𝓘(ℝ, Fin (d + t) → ℂ) 𝓘(ℝ, Fin (e + t) → ℂ) ∞ ⇑(hfEmb t) =
          ContMDiff 𝓘(ℝ, Fin (d + t) → ℂ) 𝓘(ℝ, Fin ((e - d) + (d + t)) → ℂ) ∞ ⇑(hfEmb t) := by
        congr 1
        all_goals
          first
            | exact cast_heq _ _
            | exact (cast_heq _ _).symm
            | (rw [show e + t = (e - d) + (d + t) by omega])
            | (congr 1; exact congrArg Fin (show e + t = (e - d) + (d + t) by omega))
            | (congr 1; exact congrArg (fun n => Fin n → ℂ) (show e + t = (e - d) + (d + t) by omega))
            | exact HEq.rfl
            | rfl
      exact Eq.mp eCD (hfEmb t).toContMDiffMap.2⟩
    isSmoothEmbedding_toFun := by
      have eEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (d + t) → ℂ) 𝓘(ℝ, Fin (e + t) → ℂ) ∞
            ⇑(hfEmb t) =
          Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (d + t) → ℂ) 𝓘(ℝ, Fin ((e - d) + (d + t)) → ℂ) ∞
            ⇑(hfEmb t) := by
        congr 1
        all_goals
          first
            | exact cast_heq _ _
            | exact (cast_heq _ _).symm
            | (rw [show e + t = (e - d) + (d + t) by omega])
            | (congr 1; exact congrArg Fin (show e + t = (e - d) + (d + t) by omega))
            | (congr 1; exact congrArg (fun n => Fin n → ℂ) (show e + t = (e - d) + (d + t) by omega))
            | exact HEq.rfl
            | rfl
      exact Eq.mp eEmb (hfEmb t).isSmoothEmbedding_toFun }
  have step1 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Y s t hst) (m + 2 * (e - d))).hom
      (bettiOrientedGysinPushforward ℂ (2 * (d + t)) (2 * (e + t))
        (borelApproximation D t) (borelApproximation Y t)
        (complexChartTauOrientation (d + t) (borelApproximation D t)).choose_spec.choose
        (complexChartTauOrientation (e + t) (borelApproximation Y t)).choose_spec.choose
        (TopCat.ofHom ⟨⇑(hfEmb t), (hfEmb t).isEmbedding.continuous⟩) m (m + 2 * (e - d)) (by omega) α) =
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Y s t hst) (m + 2 * (e - d))).hom
      (bettiOrientedGysinPushforward ℂ (2 * (d + t)) (2 * ((e - d) + (d + t)))
        (borelApproximation D t) (borelApproximation Y t)
        (complexChartTauOrientation (d + t) (borelApproximation D t)).choose_spec.choose
        (complexChartTauOrientation ((e - d) + (d + t)) (borelApproximation Y t)).choose_spec.choose
        (TopCat.ofHom ⟨⇑(hfEmb t), (hfEmb t).isEmbedding.continuous⟩) m (m + 2 * (e - d)) (by omega) α) :=
    congrArg _ (bettiOrientedGysinPushforward_cast_yDim
      (m := m) (t := m + 2 * (e - d)) (nD := 2 * (d + t)) (j₁ := e + t) (j₂ := (e - d) + (d + t))
      (instY₂ := (complexChartTauOrientation ((e - d) + (d + t)) (borelApproximation Y t)).choose)
      (complexChartTauOrientation (d + t) (borelApproximation D t)).choose_spec.choose
      (complexChartTauOrientation (e + t) (borelApproximation Y t)).choose_spec.choose
      (complexChartTauOrientation ((e - d) + (d + t)) (borelApproximation Y t)).choose_spec.choose
      (by omega) (hChartHEq (by omega) _ (cast_heq _ _).symm)
      (heq_complexChartTauOrientation_choose_cast (by omega) (cast_heq _ _).symm)
      (TopCat.ofHom ⟨⇑(hfEmb t), (hfEmb t).isEmbedding.continuous⟩) (by omega) (by omega) α)
  have step2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Y s t hst) (m + 2 * (e - d))).hom
      (bettiOrientedGysinPushforward ℂ (2 * (d + t)) (2 * ((e - d) + (d + t)))
        (borelApproximation D t) (borelApproximation Y t)
        (complexChartTauOrientation (d + t) (borelApproximation D t)).choose_spec.choose
        (complexChartTauOrientation ((e - d) + (d + t)) (borelApproximation Y t)).choose_spec.choose
        (TopCat.ofHom ⟨⇑(hfEmb t), (hfEmb t).isEmbedding.continuous⟩) m (m + 2 * (e - d)) (by omega) α) =
    bettiOrientedGysinPushforward ℂ (2 * (d + s)) (2 * (e + s))
      (borelApproximation D s) (borelApproximation Y s)
      (complexChartTauOrientation (d + s) (borelApproximation D s)).choose_spec.choose
      (complexChartTauOrientation (e + s) (borelApproximation Y s)).choose_spec.choose
      (TopCat.ofHom ⟨⇑(hfEmb s), (hfEmb s).isEmbedding.continuous⟩) m (m + 2 * (e - d)) (by omega)
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion D s t hst) m).hom α) := by
    refine Eq.trans ?_ (bettiOrientedGysinPushforward_cast_yDim
      (m := m) (t := m + 2 * (e - d)) (nD := 2 * (d + s)) (j₁ := (e - d) + (d + s)) (j₂ := e + s)
      (instY₂ := (complexChartTauOrientation (e + s) (borelApproximation Y s)).choose)
      (complexChartTauOrientation (d + s) (borelApproximation D s)).choose_spec.choose
      (complexChartTauOrientation ((e - d) + (d + s)) (borelApproximation Y s)).choose_spec.choose
      (complexChartTauOrientation (e + s) (borelApproximation Y s)).choose_spec.choose
      (by omega) (hChartHEq (by omega) _ (cast_heq _ _))
      (heq_complexChartTauOrientation_choose_cast (by omega) (cast_heq _ _))
      (TopCat.ofHom ⟨⇑(hfEmb s), (hfEmb s).isEmbedding.continuous⟩) (by omega) (by omega)
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion D s t hst) m).hom α))
    exact singularCohomologyMap_gysin_of_transverse_general (d + s) (d + t) (e - d) hk
      (borelApproximation D s) (borelApproximation D t) (borelApproximation Y s)
      (borelApproximation Y t) (finiteModelInclusion D s t hst) hfEmbS' hfEmbT'
      (finiteModelInclusion Y s t hst)
      (finiteModelInclusion D s t hst).hom.continuous hinclDiff' hb hj hcommTop hexact'
      (by simp) hNormal' m hmS hmT α
  exact step1.trans step2

end HodgeAtoms
