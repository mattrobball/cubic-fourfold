module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.fundamental_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.fundamental_sign_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.gysin_orientation
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth

public section

open CategoryTheory AlgebraicTopology.Singular TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- If the local orientations of two homological orientations differ by the integer
factor `ε` at every point, the fundamental class of the second times `ε` is the
fundamental class of the first. -/
theorem homologicalOrientation_zsmul_fundamentalClass_eq_of_local_eq {M E E' : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [ChartedSpace E M] [ChartedSpace E' M] {n : ℕ}
    (o : TauCeti.HomologicalOrientation M E n)
    (o' : TauCeti.HomologicalOrientation M E' n)
    (hn : Module.finrank ℝ E = n) (hn' : Module.finrank ℝ E' = n) (ε : ℤ)
    (h : ∀ x, (relativeHomologyULiftIntegralIso (pointComplementPair x) n).hom (o x).val =
      ε • (relativeHomologyULiftIntegralIso (pointComplementPair x) n).hom (o' x).val) :
    ε • o'.fundamentalClass hn' = o.fundamentalClass hn := by
  refine o.eq_fundamentalClass hn fun x ↦ ?_
  apply (ModuleCat.mono_iff_injective
    (relativeHomologyULiftIntegralIso (pointComplementPair x) n).hom).1 inferInstance
  refine Eq.trans ?_ (h x).symm
  rw [map_zsmul]
  refine (map_zsmul _ _ _).trans ?_
  congr 2
  exact o'.singularHomologyToLocalHomology_fundamentalClass hn' x

/-- The integral fundamental class of a compact complex manifold of dimension `k + 1`
is `(-1)^(k+1)` times the integral fundamental class of the homological orientation of
its complex manifold orientation. -/
theorem uliftInt_fundamentalClass_complexManifoldOrientation_eq_sign_smul {k : ℕ}
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin (k + 1) → ℂ) M] [IsManifold 𝓘(ℂ, Fin (k + 1) → ℂ) ω M]
    [IsManifold 𝓘(ℂ, Fin (k + 1) → ℂ) 1 M] [IsManifold 𝓘(ℝ, Fin (k + 1) → ℂ) 1 M]
    (cZ : AlgebraicTopology.Singular.Homology ℤ (TopCat.of M) (2 * k + 1 + 1))
    (hcZ : ∀ (x : M) (φ : OpenPartialHomeomorph M (Fin (k + 1) → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (k + 1) → ℂ) ω M → ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * k + 1 + 1)).hom cZ =
          HodgeAtoms.chartLocalClass (k + 1) φ x hx)
    (hr : 2 * Module.finrank ℂ (Fin (k + 1) → ℂ) = 2 * k + 1 + 1)
    (hd : Module.finrank ℝ (Fin (k + 1) → ℂ) = 2 * k + 1 + 1) :
    (TauCeti.uliftIntHomologyIso (TopCat.of M) (2 * k + 1 + 1)).hom
        ((((TauCeti.complexManifoldOrientation (Fin (k + 1) → ℂ) M).reindex
          (finCongr hr)).toHomologicalOrientation hd).fundamentalClass hd) =
      ((-1 : ℤ) ^ (k + 1)) • cZ := by
  letI := (HodgeAtoms.complexChartTauOrientation (k + 1) M).choose
  have hloc : ∀ x : M, (relativeHomologyULiftIntegralIso
        (pointComplementPair x) (2 * k + 1 + 1)).hom
        (((HodgeAtoms.complexChartTauOrientation (k + 1) M).choose_spec.choose) x).val =
      ((-1 : ℤ) ^ (k + 1)) • (relativeHomologyULiftIntegralIso
        (pointComplementPair x) (2 * k + 1 + 1)).hom
        ((((TauCeti.complexManifoldOrientation (Fin (k + 1) → ℂ) M).reindex
          (finCongr hr)).toHomologicalOrientation hd) x).val := by
    intro x
    refine (HodgeAtoms.complexChartTauOrientation_localClass (k + 1) M x).trans ?_
    rw [HodgeAtoms.localClass_complexManifoldOrientation k M hr hd x, smul_smul, ← pow_add,
      Even.neg_one_pow ⟨k + 1, rfl⟩, one_smul]
  have hZ := homologicalOrientation_zsmul_fundamentalClass_eq_of_local_eq
    (HodgeAtoms.complexChartTauOrientation (k + 1) M).choose_spec.choose
    (((TauCeti.complexManifoldOrientation (Fin (k + 1) → ℂ) M).reindex
      (finCongr hr)).toHomologicalOrientation hd)
    (Module.finrank_fin_fun ℝ) hd ((-1) ^ (k + 1)) hloc
  have hfundP : (TauCeti.uliftIntHomologyIso (TopCat.of M) (2 * k + 1 + 1)).hom
        (((HodgeAtoms.complexChartTauOrientation (k + 1) M).choose_spec.choose).fundamentalClass
          (Module.finrank_fin_fun ℝ)) = cZ := by
    have hinv : (TauCeti.uliftIntHomologyIso (TopCat.of M) (2 * k + 1 + 1)).hom.hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) (2 * k + 1 + 1)).inv.hom cZ) = cZ :=
      Iso.inv_hom_id_apply _ _
    have hγ := HodgeAtoms.eq_fundamentalClass_of_relativeHomologyProjection
      (n := 2 * k + 1 + 1) (M := M)
      (HodgeAtoms.complexChartTauOrientation (k + 1) M).choose_spec.choose
      ((TauCeti.uliftIntHomologyIso (TopCat.of M) (2 * k + 1 + 1)).inv.hom cZ)
      (fun x ↦ (congrArg (relativeHomologyProjection ℤ
          (pointComplementPair x) (2 * k + 1 + 1)).hom hinv).trans
        ((hcZ x (chartAt (Fin (k + 1) → ℂ) x)
          (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)).trans
          ((HodgeAtoms.complexChartTauOrientation (k + 1) M).choose_spec.choose_spec x _
            (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)).symm))
    have h2 := congrArg (TauCeti.uliftIntHomologyIso (TopCat.of M) (2 * k + 1 + 1)).hom.hom hγ
    rw [hinv] at h2
    exact h2.symm
  have hmap := congrArg (TauCeti.uliftIntHomologyIso (TopCat.of M) (2 * k + 1 + 1)).hom.hom hZ
  rw [map_zsmul, hfundP] at hmap
  have hself : ∀ z : AlgebraicTopology.Singular.Homology ℤ (TopCat.of M) (2 * k + 1 + 1),
      ((-1 : ℤ) ^ (k + 1)) • (((-1 : ℤ) ^ (k + 1)) • z) = z := by
    intro z
    rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨k + 1, rfl⟩, one_zsmul]
  rw [← hmap]
  exact (hself _).symm

/-- The sign comparison of fundamental classes at degree `n + 1 = 2 * N`, with the sign
written as `(-1)^((n + 1) * (n + 2) / 2)`. -/
theorem uliftInt_fundamentalClass_complexManifoldOrientation_cast_eq_sign_smul {N n : ℕ}
    (hN : 0 < N) (h : n + 1 = 2 * N)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin N → ℂ) M] [IsManifold 𝓘(ℂ, Fin N → ℂ) ω M]
    [IsManifold 𝓘(ℂ, Fin N → ℂ) 1 M] [IsManifold 𝓘(ℝ, Fin N → ℂ) 1 M]
    (cZ : AlgebraicTopology.Singular.Homology ℤ (TopCat.of M) (2 * N))
    (hcZ : ∀ (x : M) (φ : OpenPartialHomeomorph M (Fin N → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω M → ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * N)).hom cZ =
          HodgeAtoms.chartLocalClass N φ x hx)
    (hr : 2 * Module.finrank ℂ (Fin N → ℂ) = n + 1)
    (hd : Module.finrank ℝ (Fin N → ℂ) = n + 1) :
    (TauCeti.uliftIntHomologyIso (TopCat.of M) (n + 1)).hom
        ((((TauCeti.complexManifoldOrientation (Fin N → ℂ) M).reindex
          (finCongr hr)).toHomologicalOrientation hd).fundamentalClass hd) =
      ((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) • (LinearEquiv.cast (R := ℤ)
        (M := fun k : ℕ ↦ AlgebraicTopology.Singular.Homology ℤ (TopCat.of M) k) h.symm cZ) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hn : n = 2 * k + 1 := by omega
  subst hn
  have hε : ((-1 : ℤ) ^ ((2 * k + 1 + 1) * (2 * k + 1 + 2) / 2)) = (-1 : ℤ) ^ (k + 1) := by
    have hdiv : (2 * k + 1 + 1) * (2 * k + 1 + 2) / 2 = (k + 1) * (2 * k + 3) := by
      rw [show (2 * k + 1 + 1) * (2 * k + 1 + 2) = 2 * ((k + 1) * (2 * k + 3)) by ring]
      exact Nat.mul_div_right _ (by norm_num)
    rw [hdiv, mul_comm (k + 1) (2 * k + 3), pow_mul, Odd.neg_one_pow ⟨k + 1, by ring⟩]
  rw [hε]
  exact uliftInt_fundamentalClass_complexManifoldOrientation_eq_sign_smul
    (LinearEquiv.cast (R := ℤ)
      (M := fun k : ℕ ↦ AlgebraicTopology.Singular.Homology ℤ (TopCat.of M) k) h.symm cZ)
    (fun x φ hφ hx ↦ hcZ x φ hφ hx) hr hd

end HodgeAtoms
