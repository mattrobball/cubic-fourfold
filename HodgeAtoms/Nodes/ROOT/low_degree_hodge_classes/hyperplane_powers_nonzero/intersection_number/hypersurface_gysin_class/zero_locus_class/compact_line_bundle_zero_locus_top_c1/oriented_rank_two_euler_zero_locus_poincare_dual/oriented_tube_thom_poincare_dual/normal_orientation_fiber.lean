module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import SymplecticGeometry.Geometry.Manifold.Orientation.NormalOrientation
public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.normal_orientation_square
import TauCeti.LinearAlgebra.Orientation.ShortExact

public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- **The rank-two normal orientation at a fibre.** In the setting of
`oriented_tube_thom_poincare_dual_rank_two` at one point `z`, with `q` exact and surjective
against the tangent map of `i` at `z`, `F` the model normal fibre of finrank `2`, `N` the
two-dimensional quotient space at `z`, `p` its orientation, and the source orientation at `z`
given by the quotient-first kernel orientation from the ambient orientation and `p`: for
`d : F →L[ℝ] T_{i z} M`, `e : F ≃ₗ[ℝ] N` with `q ∘ d = e`, and
`m : F ≃L[ℝ] ν_z` sending `v` to the normal class of `d v`, the induced normal isomorphism
`e.symm.trans m` carries `p` to the intrinsic normal orientation at `z` (from the ambient
manifold orientation reindexed to `Fin ((n - 2) + finrank F)` and the source orientation),
reindexed to `Fin 2` along `finCongr hF`. The case `n = 2` is included. -/
@[blueprint "oriented_tube_thom_poincare_dual_normal_orientation_fiber"]
theorem orientedTubeThomPoincareDual_normalOrientation_fiber_rankTwo
    {n : ℕ} (hn : 2 ≤ n)
    (M : Type) [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin n → ℝ) M (Fin n))
    (Z : Set M)
    [ChartedSpace (Fin (n - 2) → ℝ) ↥Z] [IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) ∞ ↥Z]
    (i : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ↥Z M)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ F = 1 + 1)
    (hninf : (∞ : WithTop ℕ∞) ≠ 0)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ (Fin n → ℝ) - Module.finrank ℝ (Fin (n - 2) → ℝ))
    (z : ↥Z)
    {N : Type} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (hN : Module.finrank ℝ N = 1 + 1)
    (q : TangentSpace 𝓘(ℝ, Fin n → ℝ) (i z) →ₗ[ℝ] N)
    (hf : Function.Injective
      (mfderiv 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) i z).toLinearMap)
    (hExact : Function.Exact
      (mfderiv 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) i z).toLinearMap q)
    (hSurj : Function.Surjective q)
    (oSmoothZ : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (n - 2) → ℝ) ↥Z (Fin (n - 2)))
    (p : Orientation ℝ N (Fin 2))
    (hNormalFirst : oSmoothZ.orientationAt z =
      kerOrientationQuotientFirst hf hExact hSurj
        (Orientation.reindex ℝ _ (finCongr (by omega : n = 2 + (n - 2)))
          (oSmoothM.orientationAt (i z)))
        p (Module.finrank_fin_fun ℝ) hN)
    (d : F →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) (i z))
    (e : F ≃ₗ[ℝ] N) (hde : ∀ v : F, q (d v) = e v)
    (m : F ≃L[ℝ] i.isImmersion.NormalSpace z hninf)
    (hm : ∀ v : F, i.isImmersion.normalClassL z hninf (d v) = m v) :
    Orientation.map (Fin 2) (e.symm.trans m.toLinearEquiv) p =
      Orientation.reindex ℝ _ (finCongr hF)
        ((i.normalOrientation hninf hdim
          (oSmoothM.reindex (finCongr (by omega : n = (n - 2) + Module.finrank ℝ F)))
          oSmoothZ) z) := by
  have hmA : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin (n - 2) → ℝ) z) = n - 2 :=
    Module.finrank_fin_fun ℝ
  have hker : LinearMap.ker q = i.isImmersion.tangentRange z hninf := by
    rw [Manifold.IsImmersion.tangentRange_def]
    exact LinearMap.exact_iff.mp hExact
  have hrk : Module.finrank ℝ (i.isImmersion.NormalSpace z hninf) = Module.finrank ℝ F :=
    m.toLinearEquiv.finrank_eq.symm
  have hν2 : Module.finrank ℝ (i.isImmersion.NormalSpace z hninf) = 2 := hrk.trans hF
  have hsquare :
      Orientation.map (Fin 2) (e.symm.trans m.toLinearEquiv) p =
        Orientation.cokerOfExact hf (i.isImmersion.exact_mfderiv_normalClass z hninf)
          (i.isImmersion.normalClass_surjective z hninf)
          (kerOrientationQuotientFirst hf hExact hSurj
            (Orientation.reindex ℝ _ (finCongr (show n = 2 + (n - 2) by omega))
              (oSmoothM.orientationAt (i z)))
            p hmA hN)
          (Orientation.reindex ℝ _ (finCongr (Nat.add_comm 2 (n - 2)))
            (Orientation.reindex ℝ _ (finCongr (show n = 2 + (n - 2) by omega))
              (oSmoothM.orientationAt (i z))))
          hmA hν2 :=
    orientedTubeThomPoincareDual_normalOrientationSquare_rankTwo i hninf z hF q hker hf
      hExact hSurj hmA hN d e hde m hm
      (Orientation.reindex ℝ _ (finCongr (show n = 2 + (n - 2) by omega))
        (oSmoothM.orientationAt (i z))) p
  have hnormal :
      ((i.normalOrientation hninf hdim
          (oSmoothM.reindex (finCongr (show n = (n - 2) + Module.finrank ℝ F by omega)))
          oSmoothZ) z) =
        Orientation.cokerOfExact hf (i.isImmersion.exact_mfderiv_normalClass z hninf)
          (i.isImmersion.normalClass_surjective z hninf)
          (oSmoothZ.orientationAt z)
          ((oSmoothM.reindex (finCongr (show n = (n - 2) + Module.finrank ℝ F by omega))).orientationAt
            (i z))
          hmA hrk :=
    i.normalOrientation_apply hninf hdim _ oSmoothZ z hmA hrk
  rw [hsquare, hnormal, eq_comm, Orientation.reindex_finCongr_eq_iff,
    Orientation.cokerOfExact_eq_iff]
  rw [← Orientation.shortExact_eq_ofExact, Orientation.shortExact_reindex_finCongr_right,
    Orientation.shortExact_eq_ofExact, hNormalFirst, Orientation.ofExact_cokerOfExact,
    TauCeti.Manifold.Orientation.orientationAt_reindex,
    Orientation.reindex_finCongr_reindex_finCongr,
    Orientation.reindex_finCongr_reindex_finCongr]

end HodgeAtoms
