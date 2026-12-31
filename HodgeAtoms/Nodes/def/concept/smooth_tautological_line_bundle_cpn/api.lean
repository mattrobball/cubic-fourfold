module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn
import all HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn
public import HodgeAtoms.Nodes.def.concept.smooth_tautological_line_bundle_cpn.child1
public section

open Bundle
open scoped Manifold ContDiff Topology

namespace HodgeAtoms.TautologicalLineBundleCPn

/-- Smoothness at a point of a map out of a pullback of the dual tautological bundle
does not depend on using the second component's own instances or the canonical
continuous-linear-map instances. -/
theorem smoothTautologicalLineBundleCPn_snd_contMDiffAt_pullback_iff (n : ℕ) (hn : 1 ≤ n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type} [TopologicalSpace HX] {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
    {J : ModelWithCorners ℝ EX HX}
    (g : C(M, Projectivization ℂ (Fin (n + 1) → ℂ)))
    (f : TotalSpace (ℂ →L[ℂ] ℂ)
        (g *ᵖ fun p : Projectivization ℂ (Fin (n + 1) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ) → X)
    (x : TotalSpace (ℂ →L[ℂ] ℂ)
      (g *ᵖ fun p : Projectivization ℂ (Fin (n + 1) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) :
    (letI := (smoothTautologicalLineBundleCPn n hn).2.totalSpaceTopology
     letI := (smoothTautologicalLineBundleCPn n hn).2.toFiberBundle
     ContMDiffAt (I.prod 𝓘(ℝ, (ℂ →L[ℂ] ℂ))) J ∞ f x) ↔
    (letI := (smoothTautologicalLineBundleCPn n hn).1.1.totalSpaceTopology
     letI := (smoothTautologicalLineBundleCPn n hn).1.1.toFiberBundle
     letI := (smoothTautologicalLineBundleCPn n hn).1.1.toVectorBundle
     ContMDiffAt (I.prod 𝓘(ℝ, (ℂ →L[ℂ] ℂ))) J ∞ f x) :=
  Iff.rfl

/-- Smoothness at a point of a map into a pullback of the dual tautological bundle
does not depend on using the second component's own instances or the canonical
continuous-linear-map instances. -/
theorem smoothTautologicalLineBundleCPn_snd_contMDiffAt_pullback_codomain_iff (n : ℕ) (hn : 1 ≤ n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type} [TopologicalSpace HX] {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
    {J : ModelWithCorners ℝ EX HX}
    (g : C(M, Projectivization ℂ (Fin (n + 1) → ℂ)))
    (f : X → TotalSpace (ℂ →L[ℂ] ℂ)
      (g *ᵖ fun p : Projectivization ℂ (Fin (n + 1) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ))
    (x : X) :
    (letI := (smoothTautologicalLineBundleCPn n hn).2.totalSpaceTopology
     letI := (smoothTautologicalLineBundleCPn n hn).2.toFiberBundle
     ContMDiffAt J (I.prod 𝓘(ℝ, (ℂ →L[ℂ] ℂ))) ∞ f x) ↔
    (letI := (smoothTautologicalLineBundleCPn n hn).1.1.totalSpaceTopology
     letI := (smoothTautologicalLineBundleCPn n hn).1.1.toFiberBundle
     letI := (smoothTautologicalLineBundleCPn n hn).1.1.toVectorBundle
     ContMDiffAt J (I.prod 𝓘(ℝ, (ℂ →L[ℂ] ℂ))) ∞ f x) :=
  Iff.rfl

/-- The second component of `smoothTautologicalLineBundleCPn`, the dual tautological
bundle, is a complex-analytic smooth vector bundle for its own total-space topology
and fiber-bundle and vector-bundle structures: it is the Hom bundle of the
tautological subbundle and the trivial bundle. -/
theorem smoothTautologicalLineBundleCPn_snd_contMDiffVectorBundle (n : ℕ) (hn : 1 ≤ n) :
    letI := (smoothTautologicalLineBundleCPn n hn).2.totalSpaceTopology
    letI := (smoothTautologicalLineBundleCPn n hn).2.toFiberBundle
    letI := (smoothTautologicalLineBundleCPn n hn).2.toVectorBundle
    ContMDiffVectorBundle ω (ℂ →L[ℂ] ℂ)
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
      𝓘(ℂ, Fin n → ℂ) := by
  letI := (smoothTautologicalLineBundleCPn n hn).1.1.totalSpaceTopology
  letI := (smoothTautologicalLineBundleCPn n hn).1.1.toFiberBundle
  letI := (smoothTautologicalLineBundleCPn n hn).1.1.toVectorBundle
  haveI : (smoothTautologicalLineBundleCPn n hn).1.1.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω :=
    (smoothTautologicalLineBundleCPn n hn).1.2.1
  haveI : ContMDiffVectorBundle ω ℂ
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) 𝓘(ℂ, Fin n → ℂ) :=
    VectorPrebundle.contMDiffVectorBundle 𝓘(ℂ, Fin n → ℂ) _
  exact ContMDiffVectorBundle.continuousLinearMap (𝕜 := ℂ) (F₁ := ℂ)
    (E₁ := fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) (F₂ := ℂ)
    (E₂ := Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ)
    (IB := 𝓘(ℂ, Fin n → ℂ)) (n := ω)

/-- Continuity out of the dual total space can be checked using the Hom bundle
built from the first component and the trivial complex line. -/
theorem smoothTautologicalLineBundleCPn_snd_continuous_from_iff (n : ℕ) (hn : 1 ≤ n)
    {X : Type*} [TopologicalSpace X]
    (f : TotalSpace (ℂ →L[ℂ] ℂ)
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) → X) :
    (letI := (smoothTautologicalLineBundleCPn n hn).2.totalSpaceTopology
     Continuous f) ↔
    (letI := (smoothTautologicalLineBundleCPn n hn).1.1.totalSpaceTopology
     letI := (smoothTautologicalLineBundleCPn n hn).1.1.toFiberBundle
     letI := (smoothTautologicalLineBundleCPn n hn).1.1.toVectorBundle
     Continuous f) := by
  rfl

/-- The preferred trivialization of the dual tautological bundle at a point reads by
composition with the symmetric trivialization of the tautological bundle: the fibre
coordinate of `α` is `α` composed with the trivialization inverse. -/
theorem smoothTautologicalLineBundleCPn_snd_trivializationAt_apply (n : ℕ) (hn : 1 ≤ n)
    (p0 p : Projectivization ℂ (Fin (n + 1) → ℂ))
    (α : ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) :
    letI := (smoothTautologicalLineBundleCPn n hn).2.totalSpaceTopology
    letI := (smoothTautologicalLineBundleCPn n hn).2.toFiberBundle
    letI := (smoothTautologicalLineBundleCPn n hn).2.toVectorBundle
    letI := (tautologicalPrebundleCPn n).totalSpaceTopology
    letI := (tautologicalPrebundleCPn n).toFiberBundle
    letI := (tautologicalPrebundleCPn n).toVectorBundle
    (trivializationAt (ℂ →L[ℂ] ℂ)
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
      p0 ⟨p, α⟩).2 =
    α.comp ((trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule) p0).symmL ℂ p) := by
  letI := (smoothTautologicalLineBundleCPn n hn).2.totalSpaceTopology
  letI := (smoothTautologicalLineBundleCPn n hn).2.toFiberBundle
  letI := (smoothTautologicalLineBundleCPn n hn).2.toVectorBundle
  letI := (tautologicalPrebundleCPn n).totalSpaceTopology
  letI := (tautologicalPrebundleCPn n).toFiberBundle
  letI := (tautologicalPrebundleCPn n).toVectorBundle
  have htriv1 : (trivializationAt ℂ (Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ)
        p0).continuousLinearMapAt ℂ p = ContinuousLinearMap.id ℂ ℂ := by
    ext v
    simp
  have h2eq : (trivializationAt (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p)
        p0) =
      (trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule) p0).continuousLinearMap (RingHom.id ℂ)
        (trivializationAt ℂ (Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ)
          p0) :=
    hom_trivializationAt (RingHom.id ℂ) p0
  rw [h2eq]
  show ((trivializationAt ℂ (Bundle.Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ)
        p0).continuousLinearMapAt ℂ p).comp
      (α.comp ((trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule) p0).symmL ℂ p)) =
    α.comp ((trivializationAt ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ↥p.submodule) p0).symmL ℂ p)
  simp only [htriv1, ContinuousLinearMap.id_comp]

end HodgeAtoms.TautologicalLineBundleCPn
