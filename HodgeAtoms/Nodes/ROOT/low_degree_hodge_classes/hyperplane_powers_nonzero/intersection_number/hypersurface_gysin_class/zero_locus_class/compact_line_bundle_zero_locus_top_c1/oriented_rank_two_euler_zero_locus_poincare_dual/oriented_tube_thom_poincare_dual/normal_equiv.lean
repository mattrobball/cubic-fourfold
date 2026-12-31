module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- If a continuous linear map `d` from a finite-dimensional real normed space `Q`
into an ambient tangent space satisfies `q ∘ d = e` for a linear map `q` whose kernel
is the tangent range of a smooth embedding and a linear equivalence `e : Q ≃ N`, then
the normal class of `d` is a continuous linear equivalence from `Q` to the normal
space. -/
theorem existsNormalClassLCompEquiv
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V H'}
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
    {n : WithTop ℕ∞}
    (f : TauCeti.SmoothEmbedding I J n Z X)
    (x : Z) (hn : n ≠ 0)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {N : Type*} [AddCommGroup N] [Module ℝ N]
    (q : TangentSpace J (f x) →ₗ[ℝ] N)
    (hq : LinearMap.ker q = f.isImmersion.tangentRange x hn)
    (d : Q →L[ℝ] TangentSpace J (f x))
    (e : Q ≃ₗ[ℝ] N)
    (hde : ∀ v : Q, q (d v) = e v) :
    ∃ m : Q ≃L[ℝ] f.isImmersion.NormalSpace x hn,
      ∀ v : Q, f.isImmersion.normalClassL x hn (d v) = m v := by
  let φ : Q →L[ℝ] f.isImmersion.NormalSpace x hn :=
    (f.isImmersion.normalClassL x hn).comp d
  have hφ : ∀ v : Q, φ v = f.isImmersion.normalClassL x hn (d v) :=
    fun v => rfl
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun w hw => ?_
    have hnc : f.isImmersion.normalClass x hn (d w) = 0 := by
      simpa [hφ] using hw
    have hmem : d w ∈ f.isImmersion.tangentRange x hn :=
      (f.isImmersion.normalClass_eq_zero_iff x hn (d w)).1 hnc
    have hqw : q (d w) = 0 := by
      have hker : d w ∈ LinearMap.ker q := by
        rw [hq]
        exact hmem
      exact LinearMap.mem_ker.1 hker
    have hew : e w = 0 := by
      rw [← hde w]
      exact hqw
    exact e.injective (by simpa using hew)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨w, hw⟩ := f.isImmersion.normalClass_surjective x hn y
    refine ⟨e.symm (q w), ?_⟩
    have hmem : w - d (e.symm (q w)) ∈ f.isImmersion.tangentRange x hn := by
      rw [← hq, LinearMap.mem_ker, map_sub, hde]
      simp
    have hzero := (f.isImmersion.normalClass_eq_zero_iff x hn
      (w - d (e.symm (q w)))).2 hmem
    rw [map_sub] at hzero
    have heq : f.isImmersion.normalClass x hn w =
        f.isImmersion.normalClass x hn (d (e.symm (q w))) :=
      sub_eq_zero.1 hzero
    rw [hφ, Manifold.IsImmersion.normalClassL_apply, ← heq]
    exact hw
  refine ⟨(LinearEquiv.ofBijective φ.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
    fun v => ?_⟩
  simp only [Manifold.IsImmersion.normalClassL_apply,
    LinearEquiv.coe_toContinuousLinearEquiv']
  show f.isImmersion.normalClass x hn (d v) = φ v
  rw [hφ v, Manifold.IsImmersion.normalClassL_apply]

end HodgeAtoms
