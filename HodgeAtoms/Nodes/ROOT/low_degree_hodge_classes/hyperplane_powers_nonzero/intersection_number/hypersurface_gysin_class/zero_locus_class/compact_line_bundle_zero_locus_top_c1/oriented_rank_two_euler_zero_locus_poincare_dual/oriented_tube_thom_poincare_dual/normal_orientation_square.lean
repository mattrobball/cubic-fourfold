module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first
import HodgeAtoms.Nodes.change.ker_orientation_quotient_first.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.normal_orientation

public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- **The rank-two normal orientation square.** Let `i` be a smooth embedding, `z` a point of
its source, `q` a surjective linear map from the ambient tangent space at `i z` to a
two-dimensional real vector space `N` whose kernel is the tangent range of `i` and which is
exact against the tangent map of `i`, whose source tangent space has dimension `m` (any `m`,
including `0`). Let `d` be a continuous linear map from a two-dimensional normed space `Q`
into the ambient tangent space and `e : Q ≃ₗ[ℝ] N` with `q ∘ d = e`, and let
`mEquiv : Q ≃L[ℝ] ν_z` send `v` to the normal class of `d v`. For orientations `oB` of the ambient tangent space indexed by
`Fin (2 + m)` and `p` of `N`, the induced normal isomorphism `e.symm.trans mEquiv` carries
`p` to the cokernel orientation of the intrinsic normal sequence
`0 → T_z → T_{i z} → ν_z → 0` determined by the quotient-first kernel orientation (from `oB`
and `p`) and by `oB` reindexed along `Fin (2 + m) ≃ Fin (m + 2)`. -/
@[blueprint "oriented_tube_thom_poincare_dual_normal_orientation_square"]
theorem orientedTubeThomPoincareDual_normalOrientationSquare_rankTwo
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V H'}
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
    {n : WithTop ℕ∞}
    (i : TauCeti.SmoothEmbedding I J n Z X) (hn : n ≠ 0) (z : Z)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (hQ : Module.finrank ℝ Q = 2)
    {N : Type*} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (q : TangentSpace J (i z) →ₗ[ℝ] N)
    (hqker : LinearMap.ker q = i.isImmersion.tangentRange z hn)
    (hf : Function.Injective (mfderiv I J i z).toLinearMap)
    (hfg : Function.Exact (mfderiv I J i z).toLinearMap q)
    (hg : Function.Surjective q)
    {m : ℕ} (hm : Module.finrank ℝ (TangentSpace I z) = m)
    (hN : Module.finrank ℝ N = 2)
    (d : Q →L[ℝ] TangentSpace J (i z))
    (e : Q ≃ₗ[ℝ] N) (hde : ∀ v : Q, q (d v) = e v)
    (mEquiv : Q ≃L[ℝ] i.isImmersion.NormalSpace z hn)
    (hmEquiv : ∀ v : Q, i.isImmersion.normalClassL z hn (d v) = mEquiv v)
    (oB : Orientation ℝ (TangentSpace J (i z)) (Fin (2 + m)))
    (p : Orientation ℝ N (Fin 2)) :
    Orientation.map (Fin 2) (e.symm.trans mEquiv.toLinearEquiv) p =
      Orientation.cokerOfExact hf
        (i.isImmersion.exact_mfderiv_normalClass z hn)
        (i.isImmersion.normalClass_surjective z hn)
        (kerOrientationQuotientFirst hf hfg hg oB p hm hN)
        (Orientation.reindex ℝ _ (finCongr (Nat.add_comm 2 m)) oB)
        hm (mEquiv.toLinearEquiv.finrank_eq.symm.trans hQ) := by
  -- The induced normal isomorphism intertwines `q` with the normal class: for `y` in the
  -- ambient tangent space, `y - d (e.symm (q y))` lies in `ker q`, hence in the tangent
  -- range, so it has zero normal class.
  have hφ : ∀ y : TangentSpace J (i z),
      (e.symm.trans mEquiv.toLinearEquiv) (q y) =
        i.isImmersion.normalClass z hn y := by
    intro y
    have hmem : y - d (e.symm (q y)) ∈ i.isImmersion.tangentRange z hn := by
      rw [← hqker, LinearMap.mem_ker, map_sub, hde]
      simp
    have hzero := (i.isImmersion.normalClass_eq_zero_iff z hn
      (y - d (e.symm (q y)))).2 hmem
    rw [map_sub] at hzero
    have heq : i.isImmersion.normalClass z hn y =
        i.isImmersion.normalClass z hn (d (e.symm (q y))) :=
      sub_eq_zero.1 hzero
    calc (e.symm.trans mEquiv.toLinearEquiv) (q y)
        = mEquiv (e.symm (q y)) := rfl
      _ = i.isImmersion.normalClassL z hn (d (e.symm (q y))) := (hmEquiv _).symm
      _ = i.isImmersion.normalClass z hn (d (e.symm (q y))) := by
          rw [Manifold.IsImmersion.normalClassL_apply]
      _ = i.isImmersion.normalClass z hn y := heq.symm
  -- For the `q` sequence, the quotient-first kernel orientation and the reindexed ambient
  -- orientation determine `p` as cokernel orientation, by the rank-two block swap.
  have hblock : Orientation.cokerOfExact hf hfg hg
        (kerOrientationQuotientFirst hf hfg hg oB p hm hN)
        (Orientation.reindex ℝ _ (finCongr (Nat.add_comm 2 m)) oB) hm hN = p := by
    rw [kerOrientationQuotientFirst_eq_kerOfExact]
    exact orientedTubeThomPoincareDual_normalOrientation_cokerOfExact_blockSwap_rankTwo
      hf hfg hg hm hN oB p
  -- Naturality of the cokernel orientation under the square with identity tangent and
  -- ambient maps and the induced normal isomorphism on the quotient.
  have hmap := Orientation.map_cokerOfExact hf hfg hg hf
    (i.isImmersion.exact_mfderiv_normalClass z hn)
    (i.isImmersion.normalClass_surjective z hn)
    (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _)
    (e.symm.trans mEquiv.toLinearEquiv)
    (fun x => rfl) hφ
    (kerOrientationQuotientFirst hf hfg hg oB p hm hN)
    (Orientation.reindex ℝ _ (finCongr (Nat.add_comm 2 m)) oB) hm hN
  rw [hblock] at hmap
  simp only [Orientation.map_refl, Equiv.refl_apply] at hmap
  exact hmap

end HodgeAtoms
