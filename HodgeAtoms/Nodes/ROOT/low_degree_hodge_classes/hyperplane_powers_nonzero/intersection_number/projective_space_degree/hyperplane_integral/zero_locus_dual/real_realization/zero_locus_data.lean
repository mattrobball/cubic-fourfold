module

meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Parametric
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic
public import HodgeConjecture.Lemmas.LinearAlgebra.ComplexOrientation
public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization.ambient_fundamental
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization.complex_kernel_orientation
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization.coordinate_diffeomorph
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization.coordinate_zero_locus_embedding
import TauCeti.Geometry.Manifold.Complex.Orientation
import SymplecticGeometry.Geometry.Manifold.Orientation.Diffeomorph

import HodgeAtoms.Nodes.change.ker_orientation_quotient_first.api
import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.Orientation.FundamentalClass
import SymplecticGeometry.LinearAlgebra.Orientation.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.FundamentalClass
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.LinearAlgebra.Complex.Orientation
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

public section

open AlgebraicTopology Bundle CategoryTheory MonoidalCategory TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)
local notation "Z'" => ModuleCat.of ℤ (ULift ℤ : Type)

/-- Chain rule for the zero-locus embedding and its diffeomorphism from `CP m`: if
`iEmb (eDiff x) = j x` for all `x`, the real manifold derivatives compose. -/
private theorem mfderiv_iEmb_comp_eDiff_eq_j
    {E E' F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H H' H'' : Type*}
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {J : ModelWithCorners ℝ F H''}
    {M N P : Type*}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N]
    [TopologicalSpace P] [ChartedSpace H'' P]
    {eDiff : M → N} {iEmb : N → P} {j : M → P}
    (heq : ∀ x, iEmb (eDiff x) = j x)
    {x : M}
    (hDiff : MDifferentiableAt I I' eDiff x)
    (hEmb : MDifferentiableAt I' J iEmb (eDiff x)) :
    mfderiv I' J iEmb (eDiff x) ∘L mfderiv I I' eDiff x = mfderiv I J j x := by
  have hfun : j = iEmb ∘ eDiff := funext fun y => (heq y).symm
  rw [hfun, mfderiv_comp (hg := hEmb) (hf := hDiff)]

/-- At a zero of the last homogeneous coordinate section, there is an affine chart index `k`
for which the fiber coordinate of the preferred trivialization has manifold derivative equal to
projection onto the `k`-th coordinate. -/
private theorem sectionLinearization_last_coord_eq_proj (m : ℕ)
    (x : CP (m + 1))
    (hx : Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
      (MvPolynomial.X (Fin.last (m + 1))) x = 0) :
    let V := Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1
    letI : VectorBundle ℝ ℂ V.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ V.Fiber
    haveI : ∀ y, FiniteDimensional ℝ (V.Fiber y) := fun _ =>
      inferInstanceAs (FiniteDimensional ℝ ℂ)
    ∃ (k : Fin (m + 1)),
      (V.indexAt x).succAbove k = Fin.last (m + 1) ∧
      HasMFDerivAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ)
        (fun y : CP (m + 1) =>
          ((trivializationAt ℂ V.Fiber x)
            ⟨y, Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
              (MvPolynomial.X (Fin.last (m + 1))) y⟩).2) x
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℂ) k).comp
          (ContinuousLinearMap.id ℝ (Fin (m + 1) → ℂ))) := by
  -- Same affine-chart calculation as `coordinateHyperplaneSection_regular`.
  let V := Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1
  letI : VectorBundle ℝ ℂ V.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ V.Fiber
  haveI : ∀ y, FiniteDimensional ℝ (V.Fiber y) := fun _ =>
    inferInstanceAs (FiniteDimensional ℝ ℂ)
  have hzero : Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
      (MvPolynomial.X (Fin.last (m + 1))) x = 0 := hx
  have hmk : Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
      (MvPolynomial.X (Fin.last (m + 1)))
      (Projectivization.mk ℂ x.rep x.rep_ne_zero) = 0 := by
    rw [Projectivization.mk_rep x]
    exact hzero
  have hrep : x.rep (Fin.last (m + 1)) = 0 := by
    have h := (Projectivization.homogeneousSection_mk_eq_zero_iff (𝕜 := ℂ) (n := m + 1)
      (MvPolynomial.isHomogeneous_X ℂ (Fin.last (m + 1))) x.rep x.rep_ne_zero).mp hmk
    simpa using h
  have hne_rep : x.rep (V.indexAt x) ≠ 0 :=
    Projectivization.rep_indexAt_twistCore_ne_zero (𝕜 := ℂ) (n := m + 1) (1 : ℤ) x
  have hi_ne : V.indexAt x ≠ Fin.last (m + 1) := by
    intro h
    apply hne_rep
    rw [h]
    exact hrep
  obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), (V.indexAt x).succAbove k = Fin.last (m + 1) := by
    have hmem : Fin.last (m + 1) ∈ Set.range (V.indexAt x).succAbove := by
      rw [Fin.range_succAbove]
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun h => hi_ne h.symm
    exact hmem
  refine ⟨k, hk, ?_⟩
  have hcoord : ∀ y ∈ Projectivization.affineOpen (V.indexAt x),
      ((trivializationAt ℂ V.Fiber x)
        ⟨y, Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
          (MvPolynomial.X (Fin.last (m + 1))) y⟩).2 =
        (Projectivization.affineChart (V.indexAt x) y) k := by
    intro y hy
    have h1 := Projectivization.homogeneousSection_coord (𝕜 := ℂ) (n := m + 1) (d := 1)
      (P := MvPolynomial.X (Fin.last (m + 1)))
      (MvPolynomial.isHomogeneous_X ℂ (Fin.last (m + 1))) hy
    have h2 := Projectivization.twistCore_trivializationAt_apply_snd (𝕜 := ℂ) (n := m + 1)
      (1 : ℤ) x y (Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
        (MvPolynomial.X (Fin.last (m + 1))) y)
    simp only [Nat.cast_one] at h1
    rw [h2, h1, TauCeti.eval_dehomogenize]
    simp only [MvPolynomial.eval_X]
    rw [← hk, Fin.insertNth_apply_succAbove]
  have hchart_eq : ∀ y : CP (m + 1),
      Projectivization.affineChart (V.indexAt x) y =
        extChartAt 𝓘(ℝ, Fin (m + 1) → ℂ) x y := by
    intro y
    rw [TauCeti.extChartAt_model_apply_eq_chartAt_apply,
      Projectivization.chartAt_eq_affineOpenPartialHomeomorph_twistCore_indexAt
        (𝕜 := ℂ) (n := m + 1) (1 : ℤ) x,
      Projectivization.coe_affineOpenPartialHomeomorph]
  have hchart : HasMFDerivAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ)
      (extChartAt 𝓘(ℝ, Fin (m + 1) → ℂ) x) x
      (ContinuousLinearMap.id ℝ (Fin (m + 1) → ℂ)) :=
    TauCeti.hasMFDerivAt_extChartAt_self x
  have hproj : HasMFDerivAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ)
      (fun v : Fin (m + 1) → ℂ => v k) (extChartAt 𝓘(ℝ, Fin (m + 1) → ℂ) x x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℂ) k) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℂ) k).hasMFDerivAt
  have hc_g : HasMFDerivAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ)
      (fun y : CP (m + 1) => (Projectivization.affineChart (V.indexAt x) y) k) x
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℂ) k).comp
        (ContinuousLinearMap.id ℝ (Fin (m + 1) → ℂ))) := by
    have hcomp := hproj.comp x hchart
    refine hcomp.congr_of_eventuallyEq_abuse ?_
    exact Filter.EventuallyEq.of_eq (funext fun y => by rw [hchart_eq y]; exact rfl)
  have heq : (fun y : CP (m + 1) =>
        ((trivializationAt ℂ V.Fiber x)
          ⟨y, Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
            (MvPolynomial.X (Fin.last (m + 1))) y⟩).2) =ᶠ[nhds x]
      (fun y : CP (m + 1) => (Projectivization.affineChart (V.indexAt x) y) k) := by
    filter_upwards [(Projectivization.isOpen_affineOpen (V.indexAt x)).mem_nhds
        (Projectivization.mem_affineOpen_twistCore_indexAt (𝕜 := ℂ) (n := m + 1) (1 : ℤ) x)]
      with y hy
    exact hcoord y hy
  exact hc_g.congr_of_eventuallyEq_abuse heq

/-- In the two directions between linearly related atlases, the identity has
derivative the given linear equivalence or its inverse. -/
theorem hasMFDerivAt_chartedSpaceComp_id
    {𝕜 E F M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace M] [ChartedSpace E M] (B : E ≃ₜ F) (A : E ≃L[𝕜] F)
    (hBA : ∀ v, B v = A v) (x : M) :
    letI : ChartedSpace F M := B.chartedSpaceComp M
    HasMFDerivAt 𝓘(𝕜, E) 𝓘(𝕜, F) (id : M → M) x A.toContinuousLinearMap ∧
      HasMFDerivAt 𝓘(𝕜, F) 𝓘(𝕜, E) (id : M → M) x A.symm.toContinuousLinearMap := by
  letI : ChartedSpace F M := B.chartedSpaceComp M
  have hchart : chartAt F x =
      chartAt E x ≫ₕ B.toOpenPartialHomeomorph :=
    Homeomorph.chartAt_chartedSpaceComp B x
  have hcoord (v : E) (hv : v ∈ (extChartAt 𝓘(𝕜, E) x).target) :
      writtenInExtChartAt 𝓘(𝕜, E) 𝓘(𝕜, F) x (id : M → M) v = A v := by
    have hv' : v ∈ (chartAt E x).target := by
      simpa only [extChartAt_target, ModelWithCorners.range_eq_univ, Set.univ_inter,
        Set.inter_univ, modelWithCornersSelf_coe_symm, Set.preimage_id] using hv
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, id_eq, hchart, OpenPartialHomeomorph.coe_trans]
    exact (congrArg B ((chartAt E x).right_inv hv')).trans (hBA v)
  refine ⟨?_, ?_⟩
  · refine ⟨continuousAt_id, A.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓘(𝕜, E)) x] with v hv
      exact hcoord v hv
    · exact hcoord _ ((extChartAt 𝓘(𝕜, E) x).map_source (mem_extChartAt_source x))
  · have hInv (v : F) : B.symm v = A.symm v :=
      B.injective ((B.apply_symm_apply v).trans
        ((hBA (A.symm v)).trans (A.apply_symm_apply v)).symm)
    have hcoordInv (v : F) (hv : v ∈ (extChartAt 𝓘(𝕜, F) x).target) :
        writtenInExtChartAt 𝓘(𝕜, F) 𝓘(𝕜, E) x (id : M → M) v = A.symm v := by
      have hv' : v ∈ (chartAt F x).target := by
        simpa only [extChartAt_target, ModelWithCorners.range_eq_univ, Set.univ_inter,
          Set.inter_univ, modelWithCornersSelf_coe_symm, Set.preimage_id] using hv
      rw [hchart, OpenPartialHomeomorph.trans_target] at hv'
      obtain ⟨-, hv'⟩ := hv'
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
        Function.comp_id, id_eq, hchart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.coe_trans]
      exact ((chartAt E x).right_inv hv').trans (hInv v)
    refine ⟨continuousAt_id, A.symm.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓘(𝕜, F)) x] with v hv
      exact hcoordInv v hv
    · exact hcoordInv _ ((extChartAt 𝓘(𝕜, F) x).map_source (mem_extChartAt_source x))

/-- Transport of the quotient-first kernel orientation across an isomorphism of short
exact sequences whose third term is carried by the identity. -/
private theorem kerOrientationQuotientFirst_map_map
    {R A B C A' B' : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A']
    [AddCommGroup B'] [Module R B']
    [Module.Free R A] [Module.Finite R A] [Module.Free R C] [Module.Finite R C]
    [Module.Free R A'] [Module.Finite R A']
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} {f' : A' →ₗ[R] B'} {g' : B' →ₗ[R] C} {m n : ℕ}
    (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B')
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hf' : Function.Injective f') (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (hfe : ∀ x, b (f x) = f' (a x)) (hge : ∀ y, g y = g' (b y))
    (q : Orientation R B (Fin (n + m))) (p : Orientation R C (Fin n))
    (hm : Module.finrank R A = m) (hn : Module.finrank R C = n)
    (hm' : Module.finrank R A' = m) :
    Orientation.map (Fin m) a (kerOrientationQuotientFirst hf hfg hg q p hm hn) =
      kerOrientationQuotientFirst hf' hfg' hg' (Orientation.map (Fin (n + m)) b q) p hm' hn := by
  have hLeft := kerOrientationQuotientFirst_eq_kerOfExact hf hfg hg q p hm hn
  have hRight := kerOrientationQuotientFirst_eq_kerOfExact hf' hfg' hg'
    (Orientation.map (Fin (n + m)) b q) p hm' hn
  have hMid := Orientation.map_kerOfExact hf hfg hg hf' hfg' hg' a b (LinearEquiv.refl R C)
    hfe hge
    (Orientation.reindex R B
      (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)) q)
    p hm hn
  calc Orientation.map (Fin m) a (kerOrientationQuotientFirst hf hfg hg q p hm hn)
      = Orientation.map (Fin m) a (Orientation.kerOfExact hf hfg hg
          (Orientation.reindex R B
            (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)) q)
          p hm hn) :=
        congrArg (Orientation.map (Fin m) a) hLeft
    _ = Orientation.kerOfExact hf' hfg' hg'
        (Orientation.map (Fin (m + n)) b
          (Orientation.reindex R B
            (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)) q))
        (Orientation.map (Fin n) (LinearEquiv.refl R C) p)
        (a.finrank_eq.symm.trans hm) ((LinearEquiv.refl R C).finrank_eq.symm.trans hn) := hMid
    _ = Orientation.kerOfExact hf' hfg' hg'
        (Orientation.reindex R B'
          (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv))
          (Orientation.map (Fin (n + m)) b q))
        p (a.finrank_eq.symm.trans hm) ((LinearEquiv.refl R C).finrank_eq.symm.trans hn) := by
        rw [Orientation.map_reindex, Orientation.map_refl, Equiv.refl_apply]
    _ = kerOrientationQuotientFirst hf' hfg' hg' (Orientation.map (Fin (n + m)) b q) p hm' hn :=
        hRight.symm

private theorem orientationAgreement_and_push (n : ℕ) :
    let dim := (2 * (n + 1)) - (1 + 1)
    ∀ (N X : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N]
      [ChartedSpace (Fin dim → ℝ) N]
      [IsManifold 𝓘(ℝ, Fin dim → ℝ) 1 N] [TopologicalSpace X]
      (δ : (CP n) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin dim → ℝ)⟯ N)
      (g : C(N, X)) (j : C(CP n, X)) (hgj : g.comp δ.toHomeomorph.toContinuousMap = j),
      let q := (TauCeti.complexManifoldOrientation (Fin n → ℂ) (CP n)).reindex
        (finCongr (by simp only [Module.finrank_fin_fun, dim]; omega :
          2 * Module.finrank ℂ (Fin n → ℂ) = dim))
      let r := q.map δ (by simp) (by simp)
      let oZ : TauCeti.HomologicalOrientation N (Fin dim → ℝ) dim :=
        if h0 : dim = 0 then
          Eq.mp (congrArg (fun k => TauCeti.HomologicalOrientation N (Fin dim → ℝ) k) h0.symm)
            ((r.reindex (finCongr h0)).toHomologicalOrientationOfZeroDim)
        else
          Eq.mp (congrArg (fun k => TauCeti.HomologicalOrientation N (Fin dim → ℝ) k)
              (by omega : (dim - 1) + 1 = dim))
            ((r.reindex (finCongr (by omega : dim = (dim - 1) + 1)
              )).toHomologicalOrientation ((Module.finrank_fin_fun ℝ).trans (by omega)))
      (∀ (hd : 0 < dim) (z : N), oZ z =
        Eq.mp (congrArg (TauCeti.LocalOrientation N z)
            (by omega : (dim - 1) + 1 = dim))
          (TauCeti.localOrientationOfManifoldOrientation
            (r.reindex (finCongr (by omega : dim = (dim - 1) + 1)))
            ((Module.finrank_fin_fun ℝ).trans (by omega : dim = (dim - 1) + 1)) z)) ∧
      (∀ (hd : dim = 0) (z : N), oZ z =
        Eq.mp (congrArg (TauCeti.LocalOrientation N z) hd.symm)
          ((r.reindex (finCongr hd)).localOrientationOfZeroDim z)) ∧
      oZ.mapFundamentalClass (Module.finrank_fin_fun ℝ) g =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n)).obj Z').map
          (TopCat.ofHom j)).hom (projectiveComplexFundamentalClass n) := by
  cases n with
  | zero =>
    intro dim N X _ _ _ _ _ _ δ g j hgj q r oZ
    have apply_mp {n n' : ℕ} (h : n = n')
        (oz : TauCeti.HomologicalOrientation N (Fin dim → ℝ) n) (z : N) :
        (Eq.mp (congrArg (fun k => TauCeti.HomologicalOrientation N (Fin dim → ℝ) k) h) oz) z =
          Eq.mp (congrArg (fun k => TauCeti.LocalOrientation N z k) h) (oz z) := by
      subst h
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro hd z
      have hd0 : dim = 0 := rfl
      exact absurd hd (by omega)
    · intro hd z
      rw [show oZ = (if h0 : dim = 0 then
          Eq.mp (congrArg (fun k => TauCeti.HomologicalOrientation N (Fin dim → ℝ) k) h0.symm)
            ((r.reindex (finCongr h0)).toHomologicalOrientationOfZeroDim)
        else
          Eq.mp (congrArg (fun k => TauCeti.HomologicalOrientation N (Fin dim → ℝ) k)
              (by omega : (dim - 1) + 1 = dim))
            ((r.reindex (finCongr (by omega : dim = (dim - 1) + 1)
              )).toHomologicalOrientation ((Module.finrank_fin_fun ℝ).trans (by omega)))) from rfl,
        dite_eq_left hd]
      rw [apply_mp hd.symm]
      rw [TauCeti.Manifold.Orientation.toHomologicalOrientationOfZeroDim_apply]
    · haveI : Subsingleton (CP 0) := TauCeti.projectivization_subsingleton_iff_rank_le_one.mpr (by
        rw [← Module.finrank_eq_rank]
        exact_mod_cast (show Module.finrank ℂ (Fin 1 → ℂ) ≤ 1 by simp))
      haveI : Subsingleton N := δ.symm.injective.subsingleton
      let x : CP 0 := Projectivization.mk ℂ (fun _ => 1) (by
        intro h
        simpa using congrFun h (0 : Fin 1))
      haveI : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
      have hSource : q.orientationAt x = positiveOrientation := by
        have hb := (Pi.basisFun ℂ (Fin 0)).complexOrientation_eq_reindex
          (by simp : 0 = Module.finrank ℂ (Fin 0 → ℂ))
        rw [Module.Basis.orientation_isEmpty, Orientation.reindex_positiveOrientation] at hb
        exact (TauCeti.orientationAt_reindex_complexManifoldOrientation
          (finCongr (by simp : 2 * Module.finrank ℂ (Fin 0 → ℂ) = 2 * 0)) x).trans hb.symm
      have hTarget : r.orientationAt (δ x) = positiveOrientation := by
        have hpres := TauCeti.Manifold.Orientation.isOrientationPreservingAt_map
          q δ (by simp) (by simp) x
        have hmap := (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
          q r (⇑δ) x (δ.mfderivToContinuousLinearEquiv (by simp) x)
          (Diffeomorph.mfderivToContinuousLinearEquiv_coe δ (by simp))).mp hpres
        rw [hSource, Orientation.map_positiveOrientation_of_isEmpty] at hmap
        exact hmap.symm
      have hqZ : oZ = r.toHomologicalOrientationOfZeroDim := by
        dsimp only [oZ]
        rw [dite_eq_left (rfl : 2 * 0 = 0)]
        change (r.reindex (finCongr (rfl : 0 = 0))).toHomologicalOrientationOfZeroDim = _
        rw [finCongr_refl, TauCeti.Manifold.Orientation.reindex_refl]
      have hc := r.fundamentalClass_toHomologicalOrientationOfZeroDim_of_subsingleton (δ x)
      rw [ite_eq_left hTarget] at hc
      rw [TauCeti.HomologicalOrientation.mapFundamentalClass_def, hqZ, hc,
        projectiveComplexFundamentalClass_zero]
      have hx : g (δ x) = j x := DFunLike.congr_fun hgj x
      have hn := TauCeti.homologyMap_singularHomology₀Section_apply (M := Z')
        (TopCat.ofHom g) (δ x) (ULift.up 1)
      change _ = (singularHomology₀Section Z' (X := TopCat.of X) (g (δ x))).hom (ULift.up 1) at hn
      rw [hx] at hn
      rw [TauCeti.singularHomologyFunctor_obj_map Z' (2 * 0) (TopCat.ofHom g),
        TauCeti.singularHomologyFunctor_obj_map Z' (2 * 0) (TopCat.ofHom j)]
      have hj := TauCeti.homologyMap_singularHomology₀Section_apply (M := Z')
        (TopCat.ofHom j) x (ULift.up 1)
      exact hn.trans hj.symm
  | succ k =>
    intro dim N X _ _ _ _ _ _ δ g j hgj q r oZ
    have apply_mp {n n' : ℕ} (h : n = n')
        (oz : TauCeti.HomologicalOrientation N (Fin dim → ℝ) n) (z : N) :
        (Eq.mp (congrArg (fun k => TauCeti.HomologicalOrientation N (Fin dim → ℝ) k) h) oz) z =
          Eq.mp (congrArg (fun k => TauCeti.LocalOrientation N z k) h) (oz z) := by
      subst h
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro hd z
      have hd0 : dim ≠ 0 := by dsimp [dim]; omega
      rw [show oZ = (if h0 : dim = 0 then
          Eq.mp (congrArg (fun k => TauCeti.HomologicalOrientation N (Fin dim → ℝ) k) h0.symm)
            ((r.reindex (finCongr h0)).toHomologicalOrientationOfZeroDim)
        else
          Eq.mp (congrArg (fun k => TauCeti.HomologicalOrientation N (Fin dim → ℝ) k)
              (by omega : (dim - 1) + 1 = dim))
            ((r.reindex (finCongr (by omega : dim = (dim - 1) + 1)
              )).toHomologicalOrientation ((Module.finrank_fin_fun ℝ).trans (by omega)))) from rfl,
        dite_eq_right hd0]
      rw [apply_mp (by omega : (dim - 1) + 1 = dim)]
      rw [TauCeti.Manifold.Orientation.toHomologicalOrientation_apply]
    · intro hd z
      have hd0 : dim ≠ 0 := by dsimp [dim]; omega
      exact absurd hd hd0
    · haveI : (𝓘(ℝ, Fin dim → ℝ)).Boundaryless :=
        modelWithCornersSelf_boundaryless ℝ (Fin dim → ℝ)
      have hdimN : Module.finrank ℝ (Fin dim → ℝ) = (2 * k + 1) + 1 :=
        (Module.finrank_fin_fun ℝ).trans (by dsimp [dim]; omega)
      have hdimC : Module.finrank ℝ (Fin (k + 1) → ℂ) = (2 * k + 1) + 1 := by
        rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]
        omega
      have hqZ : oZ = r.toHomologicalOrientation hdimN := by
        dsimp only [oZ]
        have hd0 : dim ≠ 0 := by dsimp [dim]; omega
        rw [dite_eq_right hd0]
        change (r.reindex (finCongr (rfl : dim = dim))).toHomologicalOrientation hdimN = _
        rw [finCongr_refl, TauCeti.Manifold.Orientation.reindex_refl]
      -- Compare the native projective model with the Euclidean one used for the class.
      let A := (EuclideanSpace.equiv (Fin (k + 1)) ℂ).symm
      let Φ := A.toDiffeomorph
      let E := EuclideanSpace ℂ (Fin (k + 1))
      letI : ChartedSpace E (CP (k + 1)) := Φ.toHomeomorph.chartedSpaceComp (CP (k + 1))
      haveI hComplex :=
        (Φ.isManifold_chartedSpaceComp (CP (k + 1))).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
      letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
      haveI := hComplex.restrictScalars ℝ
      let AReal : (Fin (k + 1) → ℂ) ≃L[ℝ] E := A.restrictScalars' ℝ
      let δE := (Φ.chartedSpaceCompDiffeomorph (CP (k + 1))).symm.restrictScalars' ℝ
      have hδE : ⇑δE = (id : (CP (k + 1)) → (CP (k + 1))) := by
        simp only [δE, Diffeomorph.coe_restrictScalars',
          Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm]
      have hδMap : δE.toHomeomorph.toContinuousMap = ContinuousMap.id (CP (k + 1)) :=
        ContinuousMap.ext fun x => congrFun hδE x
      let qE := (TauCeti.complexManifoldOrientation E (CP (k + 1))).reindex
        (finCongr (by rw [finrank_euclideanSpace_fin]; omega :
          2 * Module.finrank ℂ E = (2 * k + 1) + 1))
      have hdimE : Module.finrank ℝ E = (2 * k + 1) + 1 := by
        rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
        omega
      have hpres (x : CP (k + 1)) :
          TauCeti.Manifold.Orientation.IsOrientationPreservingAt q qE (⇑δE) x := by
        have hd : mfderiv 𝓘(ℝ, Fin (k + 1) → ℂ) 𝓘(ℝ, E) (⇑δE) x =
            AReal.toContinuousLinearMap := by
          rw [hδE]
          have hA (v : Fin (k + 1) → ℂ) : Φ.toHomeomorph v = AReal v := by
            change Φ v = AReal v
            simp only [Φ, AReal, ContinuousLinearEquiv.coe_toDiffeomorph,
              ContinuousLinearEquiv.coe_restrictScalars']
          exact (hasMFDerivAt_chartedSpaceComp_id Φ.toHomeomorph AReal hA x).1.mfderiv
        rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
          q qE (⇑δE) x AReal hd.symm]
        exact (TauCeti.map_orientationAt_reindex_complexManifoldOrientation
          (by rw [Module.finrank_fin_fun]; omega :
            2 * Module.finrank ℂ (Fin (k + 1) → ℂ) = (2 * k + 1) + 1)
          (by rw [finrank_euclideanSpace_fin]; omega) A x).trans
            (TauCeti.orientationAt_reindex_complexManifoldOrientation _
              (δE x)).symm
      have hcomp := Diffeomorph.mapFundamentalClass_toHomologicalOrientation
        hdimC hdimE q qE δE (by simp) hpres
      rw [hδMap, TauCeti.HomologicalOrientation.mapFundamentalClass_id] at hcomp
      have hNative : (q.toHomologicalOrientation hdimC).fundamentalClass hdimC =
          projectiveComplexFundamentalClass (k + 1) :=
        hcomp.trans (projectiveComplexFundamentalClass_succ k).symm
      rw [hqZ]
      change (r.toHomologicalOrientation hdimN).mapFundamentalClass hdimN g = _
      rw [TauCeti.Manifold.Orientation.mapFundamentalClass_toHomologicalOrientation_map_comp
        hdimC hdimN q δ (by simp) g, hgj, TauCeti.HomologicalOrientation.mapFundamentalClass_def,
        hNative] <;> rfl

@[blueprint "real_realization_zero_locus_data"]
theorem projectiveHyperplaneZeroLocusData (m : ℕ) :
    let V := Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1
    letI : VectorBundle ℝ ℂ V.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ V.Fiber
    haveI : ∀ x, FiniteDimensional ℝ (V.Fiber x) := fun _ =>
      inferInstanceAs (FiniteDimensional ℝ ℂ)
    let o : VectorBundleOrientation ℂ V.Fiber (Fin (1 + 1)) :=
      VectorBundleOrientation.reindex (finCongr (by simp))
        (VectorBundleOrientation.complex ℂ V.Fiber)
    let f := Function.ExtendByZero.linearMap ℂ ℂ
      (Fin.castSucc : Fin (m + 1) → Fin (m + 2))
    let hf : Function.Injective f := by
      intro v w h
      funext i
      have hi := congrFun h i.castSucc
      change Function.extend Fin.castSucc v 0 i.castSucc =
        Function.extend Fin.castSucc w 0 i.castSucc at hi
      rwa [Function.Injective.extend_apply (Fin.castSucc_injective _),
        Function.Injective.extend_apply (Fin.castSucc_injective _)] at hi
    let j : C(CP m, CP (m + 1)) :=
      ⟨Projectivization.map f hf, (Projectivization.contMDiff_map f hf 0).continuous⟩
    let Phi : (Fin (m + 1) → ℂ) ≃L[ℝ] (Fin (2 * (m + 1)) → ℝ) :=
      ((Complex.piBasisOneI (m + 1)).reindex (finCongr (by ring))).equivFunL
    let e := Phi.toHomeomorph.chartedSpaceComp (CP (m + 1))
    letI : ChartedSpace (Fin (2 * (m + 1)) → ℝ) (CP (m + 1)) := e
    ∀ (_ : IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ∞ (CP (m + 1)))
      (_ : ContMDiffVectorBundle ∞ ℂ V.Fiber 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ))
      (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) (CP (m + 1))
        (Fin (2 * (m + 1))))
      (hComplexOrientation : ∀ x,
        oSmoothM.orientationAt x = (Pi.basisFun ℝ (Fin (2 * (m + 1)))).orientation)
      (hPhi : Orientation.map (Fin (2 * (m + 1))) Phi.toLinearEquiv
        (Orientation.reindex ℝ _ (finCongr (by simp))
          (TauCeti.complexOrientation (Fin (m + 1) → ℂ))) =
        (Pi.basisFun ℝ (Fin (2 * (m + 1)))).orientation)
      (s : ContMDiffSection 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ℂ ∞ V.Fiber)
      (hreg : TauCeti.IsRegularSectionParameter (X := Fin (2 * (m + 1)) → ℝ) (Λ := Unit)
        (M := (CP (m + 1))) (B := (CP (m + 1))) (F := ℂ) (E := V.Fiber)
        (fun z : (CP (m + 1)) × Unit => z.1) (fun z => s z.1) ())
      (hs : ∀ x : CP (m + 1), s x = Projectivization.homogeneousSection 1
        (MvPolynomial.X (Fin.last (m + 1))) x),
    ∃ (Z : Set (CP (m + 1))) (hZ : Z = {x : (CP (m + 1)) | s x = 0})
      (hZImage : Z = Set.range j)
      (_ : ChartedSpace (Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) ↥Z)
      (_ : IsManifold 𝓘(ℝ, Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) ∞ ↥Z)
      (_ : CompactSpace ↥Z)
      (iEmb : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin ((2 * (m + 1)) - (1 + 1)) → ℝ)
        𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ∞ ↥Z (CP (m + 1)))
      (hi : ∀ z : ↥Z, iEmb z = (z : CP (m + 1)))
      (hKer : ∀ z : ↥Z,
        iEmb.isImmersion.tangentRange z (by simp) =
          LinearMap.ker (TauCeti.sectionLinearization (F := ℂ)
            𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) (fun y : CP (m + 1) => y)
            (fun y => (s y : V.Fiber y)) (iEmb z)).toLinearMap)
      (oSmoothZ : TauCeti.Manifold.Orientation
        𝓘(ℝ, Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) ↥Z
        (Fin ((2 * (m + 1)) - (1 + 1))))
      (hNormalFirst : ∀ z : ↥Z,
        let ds := (TauCeti.sectionLinearization (F := ℂ)
          𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) (fun y : CP (m + 1) => y)
          (fun y => (s y : V.Fiber y)) (iEmb z)).toLinearMap
        let di := (mfderiv 𝓘(ℝ, Fin ((2 * (m + 1)) - (1 + 1)) → ℝ)
          𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) iEmb z).toLinearMap
        have hi' : Function.Injective di :=
          (iEmb.isImmersion.isDiffImmersionAt (by simp) z).mfderiv_injective
        have hexact : Function.Exact di ds := LinearMap.exact_iff.mpr (hKer z).symm
        have hsurj : Function.Surjective ds := by
          apply (TauCeti.isRegularSectionParameter_iff.mp hreg) (iEmb z)
          change s (iEmb z) = 0
          rw [hi z]
          exact (Set.ext_iff.mp hZ (z : CP (m + 1))).mp z.property
        oSmoothZ.orientationAt z =
          kerOrientationQuotientFirst hi' hexact hsurj
            (Orientation.reindex ℝ _ (finCongr (by omega :
              (2 * (m + 1)) = (1 + 1) + ((2 * (m + 1)) - (1 + 1))))
              (oSmoothM.orientationAt (iEmb z)))
            (o (iEmb z)) (Module.finrank_fin_fun ℝ)
            (((trivializationAt ℂ V.Fiber (iEmb z)).continuousLinearEquivAt ℝ (iEmb z)
              (FiberBundle.mem_baseSet_trivializationAt' (iEmb z))).toLinearEquiv.finrank_eq.trans
                Complex.finrank_real_complex))
      (oZ : TauCeti.HomologicalOrientation ↥Z
        (Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) ((2 * (m + 1)) - (1 + 1)))
      (hZPos : ∀ (hd : 0 < (2 * (m + 1)) - (1 + 1)) (z : ↥Z), oZ z =
        Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z)
            (by omega : ((2 * (m + 1)) - (1 + 1) - 1) + 1 = (2 * (m + 1)) - (1 + 1)))
          (TauCeti.localOrientationOfManifoldOrientation
            (oSmoothZ.reindex (finCongr (by omega :
              (2 * (m + 1)) - (1 + 1) = ((2 * (m + 1)) - (1 + 1) - 1) + 1)))
            ((Module.finrank_fin_fun ℝ).trans (by omega :
              (2 * (m + 1)) - (1 + 1) = ((2 * (m + 1)) - (1 + 1) - 1) + 1)) z))
      (hZZero : ∀ (hd : (2 * (m + 1)) - (1 + 1) = 0) (z : ↥Z),
        oZ z = Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z) hd.symm)
          ((oSmoothZ.reindex (finCongr hd)).localOrientationOfZeroDim z)),
      let oM := Eq.mp
        (congrArg (TauCeti.HomologicalOrientation (CP (m + 1)) (Fin (2 * (m + 1)) → ℝ))
          (by omega : (2 * (m + 1) - 1) + 1 = 2 * (m + 1)))
        ((oSmoothM.reindex (finCongr (by omega :
          2 * (m + 1) = (2 * (m + 1) - 1) + 1))).toHomologicalOrientation
          ((Module.finrank_fin_fun ℝ).trans (by omega :
            2 * (m + 1) = (2 * (m + 1) - 1) + 1)))
      let g := (TopCat.ofHom ⟨(iEmb : ↥Z → CP (m + 1)), iEmb.toContinuousMap.continuous⟩ :
        (TopCat.of ↥Z) ⟶ (TopCat.of (CP (m + 1))))
      oM.fundamentalClass (Module.finrank_fin_fun ℝ) =
        projectiveComplexFundamentalClass (m + 1) ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (m + 1) - (1 + 1))).obj (Z')).map g).hom
          (oZ.fundamentalClass (Module.finrank_fin_fun ℝ)) =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj (Z')).map
          (TopCat.ofHom j)).hom (projectiveComplexFundamentalClass m) := by
  intro V o f hf j Phi e hMan hVB oSmoothM hComplexOrientation hPhi s hreg hs
  haveI := hMan
  haveI := hVB
  letI : VectorBundle ℝ ℂ V.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ V.Fiber
  haveI : ∀ x, FiniteDimensional ℝ (V.Fiber x) := fun _ =>
    inferInstanceAs (FiniteDimensional ℝ ℂ)
  have hEmb := projectiveHyperplane_zeroLocus_embedding m s hreg hs
  have hDiff := projectiveHyperplane_zeroLocus_diffeomorph m s hreg hs
  have hAmb := projectiveHyperplaneAmbientFundamental m hMan oSmoothM hComplexOrientation hPhi
  let hm : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hsm : ContMDiff 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)
      (𝓘(ℝ, Fin (2 * (m + 1)) → ℝ).prod (modelWithCornersSelf ℝ ℂ)) ∞
      (fun x => (⟨x, s x⟩ : Bundle.TotalSpace ℂ V.Fiber)) := s.contMDiff
  have hsurj : ∀ x : CP (m + 1), s x = 0 → Function.Surjective
      ⇑(TauCeti.sectionLinearization 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) id (fun x => s x) x) :=
    fun x hx => (TauCeti.isRegularSectionParameter_iff.mp hreg) x hx
  have hE : Module.finrank ℝ (Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) + Module.finrank ℝ ℂ =
      Module.finrank ℝ (Fin (2 * (m + 1)) → ℝ) := by
    simp only [Module.finrank_fin_fun, Complex.finrank_real_complex]
    omega
  let Z : Set (CP (m + 1)) := {x : CP (m + 1) | s x = 0}
  letI : ChartedSpace (Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) ↥Z :=
    SymplecticGeometry.transverseZeroSetChartedSpace hm hsm hsurj hE
  let iEmb := TauCeti.SmoothEmbedding.ofTransverseSection hm hsm hsurj hE
  obtain ⟨hRange, -, hManZ, hCompact, hi, hKer⟩ := hEmb
  obtain ⟨eDiff, heDiff⟩ := hDiff
  haveI : IsManifold 𝓘(ℝ, Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) 1 ↥Z :=
    hManZ.of_le (by simp)
  haveI : IsManifold 𝓘(ℝ, Fin m → ℂ) 1 (CP m) :=
    ((inferInstance : IsManifold 𝓘(ℂ, Fin m → ℂ) ∞ (CP m)).restrictScalars ℝ).of_le (by simp)
  haveI : CompactSpace ↥Z := hCompact
  let d : ℕ := (2 * (m + 1)) - (1 + 1)
  have hdeg_of_ne (hd0 : d ≠ 0) : (d - 1) + 1 = d := by omega
  have hre_of_ne (hd0 : d ≠ 0) : d = (d - 1) + 1 := (hdeg_of_ne hd0).symm
  let oSrc : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin m → ℂ) (CP m) (Fin d) :=
    (TauCeti.complexManifoldOrientation (Fin m → ℂ) (CP m)).reindex
      (finCongr (by
        simp only [d, Module.finrank_fin_fun]
        omega))
  let oSmoothZ : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin d → ℝ) ↥Z (Fin d) :=
    oSrc.map eDiff (by simp) (by simp only [d, Fintype.card_fin, Module.finrank_fin_fun])
  let oZ : TauCeti.HomologicalOrientation ↥Z (Fin d → ℝ) d :=
    if hd0 : d = 0 then
      Eq.mp (congrArg (fun k => TauCeti.HomologicalOrientation ↥Z (Fin d → ℝ) k) hd0.symm)
        ((oSmoothZ.reindex (finCongr hd0)).toHomologicalOrientationOfZeroDim)
    else
      Eq.mp (congrArg (fun k => TauCeti.HomologicalOrientation ↥Z (Fin d → ℝ) k)
          (hdeg_of_ne hd0))
        ((oSmoothZ.reindex (finCongr (hre_of_ne hd0))).toHomologicalOrientation
          ((Module.finrank_fin_fun ℝ).trans (hre_of_ne hd0)))
  let gC : C(↥Z, CP (m + 1)) := ⟨(iEmb : ↥Z → CP (m + 1)), iEmb.toContinuousMap.continuous⟩
  have hje (x : CP m) : iEmb (eDiff x) = j x := (hi (eDiff x)).trans (heDiff x)
  have hComp : gC.comp eDiff.toHomeomorph.toContinuousMap = j := ContinuousMap.ext hje
  have hagree := orientationAgreement_and_push m ↥Z (CP (m + 1)) eDiff gC j hComp
  obtain ⟨hZPos, hZZero, hPushZ⟩ := hagree
  refine ⟨Z, rfl, hRange, inferInstance, hManZ, hCompact, iEmb, hi, hKer,
      oSmoothZ, ?_, oZ, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := eDiff.surjective z
    let y : CP (m + 1) := iEmb (eDiff x)
    have hy : s y = 0 := by
      change s (iEmb (eDiff x)) = 0
      rw [hi]
      exact (eDiff x).property
    obtain ⟨k, -, hproj⟩ := sectionLinearization_last_coord_eq_proj m y
      ((hs y).symm.trans hy)
    let a : (Fin m → ℂ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      (eDiff.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    let b : (Fin (m + 1) → ℂ) ≃ₗ[ℝ] (Fin (2 * (m + 1)) → ℝ) := Phi.toLinearEquiv
    let t := trivializationAt ℂ V.Fiber y
    have ht : y ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
    letI : MemTrivializationAtlas t := inferInstanceAs
      (MemTrivializationAtlas (trivializationAt ℂ V.Fiber y))
    let fC : (Fin m → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ) :=
      (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) (⇑j) x).toLinearMap
    let gC : (Fin (m + 1) → ℂ) →ₗ[ℂ] V.Fiber y :=
      (t.symmL ℂ y).toLinearMap.comp (LinearMap.proj k)
    let di := (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)
      (⇑iEmb) (eDiff x)).toLinearMap
    let ds := (TauCeti.sectionLinearization (F := ℂ) 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)
      (id : (CP (m + 1)) → (CP (m + 1))) (fun u => s u) y).toLinearMap
    have hdi : Function.Injective di :=
      (iEmb.isImmersion.isDiffImmersionAt (by simp) (eDiff x)).mfderiv_injective
    have hdids : Function.Exact di ds := LinearMap.exact_iff.mpr (hKer (eDiff x)).symm
    have hds : Function.Surjective ds := hsurj y hy
    -- Compare the differential of the embedded diffeomorphism with the complex differential.
    have hjC : MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) (⇑j) x :=
      (Projectivization.contMDiff_map f hf 1).mdifferentiableAt (by simp)
    have hjR : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) (⇑j) x := by
      simpa only [modelWithCornersSelf_restrictScalars] using hjC.restrictScalars ℝ
    have hChart (u : CP (m + 1)) :
        HasMFDerivAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)
          (id : (CP (m + 1)) → (CP (m + 1))) u Phi.toContinuousLinearMap :=
      (hasMFDerivAt_chartedSpaceComp_id Phi.toHomeomorph Phi (fun _ => rfl) u).1
    have hfe : ∀ v, b (fC v) = di (a v) := by
      intro v
      have hincl :=
        mfderiv_iEmb_comp_eDiff_eq_j hje
          (eDiff.contMDiff.mdifferentiableAt (by simp) :
            MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℝ) (⇑eDiff) x)
          (iEmb.contMDiff.mdifferentiableAt (by simp) :
            MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)
              (⇑iEmb) (eDiff x))
      have hchartj := ((hChart (j x)).comp x hjR.hasMFDerivAt).mfderiv
      have hv := DFunLike.congr_fun hincl v
      have hw := DFunLike.congr_fun hchartj v
      have ha : a v = mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℝ) (⇑eDiff) x v :=
        DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe (x := x) eDiff (by simp)) v
      rw [ha]
      exact (congrArg Phi (hjC.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).symm
        ).trans (hw.symm.trans hv.symm)
    -- Read the derivative of the bundle coordinate in the two base atlases.
    let coord : (CP (m + 1)) → ℂ := fun u => (t ⟨u, s u⟩).2
    let proj : (Fin (m + 1) → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj k
    have hCoordN : HasMFDerivAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ) coord y
        (proj.comp (ContinuousLinearMap.id ℝ (Fin (m + 1) → ℂ))) := by
      apply hproj.congr_of_eventuallyEq_abuse
      filter_upwards [] with u
      exact congrArg (fun w : V.Fiber u => (t ⟨u, w⟩).2) (hs u)
    have hChartInv : HasMFDerivAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℂ)
        (id : (CP (m + 1)) → (CP (m + 1))) y Phi.symm.toContinuousLinearMap :=
      (hasMFDerivAt_chartedSpaceComp_id Phi.toHomeomorph Phi (fun _ => rfl) y).2
    have hCoordB : HasMFDerivAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) 𝓘(ℝ, ℂ) coord y
        ((proj.comp (ContinuousLinearMap.id ℝ (Fin (m + 1) → ℂ))).comp
          Phi.symm.toContinuousLinearMap) :=
      HasMFDerivAt.comp (f := id) (g := coord) y hCoordN hChartInv
    have hCoordApply (v : Fin (m + 1) → ℂ) :
        mfderiv 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) 𝓘(ℝ, ℂ) coord y (b v) = v k := by
      refine (DFunLike.congr_fun hCoordB.mfderiv (b v)).trans ?_
      change proj (Phi.symm (Phi v)) = _
      exact (congrArg proj (Phi.symm_apply_apply v)).trans (ContinuousLinearMap.proj_apply k v)
    have hge : ∀ v, gC v = ds (b v) := by
      intro v
      have hlin := TauCeti.sectionLinearization_eq_symmL_comp
        (b := id) (s := fun u => s u) (x := y) (e := t) continuousAt_id ht hCoordB.mdifferentiableAt hy
      let dcoord := mvfderiv 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) coord y
      have hv : ds (b v) = ((t.symmL ℝ y).comp dcoord) (b v) :=
        DFunLike.congr_fun hlin (b v)
      have hReal : ds (b v) = t.symmL ℝ y (v k) :=
        hv.trans ((ContinuousLinearMap.comp_apply (t.symmL ℝ y) dcoord (b v)).trans
          (congrArg (t.symmL ℝ y) ((mvfderiv_apply_eq_mfderiv_apply _ _ _).trans (hCoordApply v))))
      change t.symmL ℂ y (v k) = ds (b v)
      rw [hReal, Bundle.Trivialization.symmL_apply (R := ℂ) t ht,
        Bundle.Trivialization.symmL_apply (R := ℝ) t ht]
    have hfC : Function.Injective fC := by
      intro v w h
      apply a.injective
      exact hdi ((hfe v).symm.trans ((congrArg b h).trans (hfe w)))
    have hgC : Function.Surjective gC := by
      intro c
      obtain ⟨v, hv⟩ := hds c
      exact ⟨b.symm v, (hge _).trans ((congrArg ds (b.apply_symm_apply v)).trans hv)⟩
    have hexactC : Function.Exact fC gC := by
      intro v
      constructor
      · intro hv
        obtain ⟨u, hu⟩ := (hdids (b v)).mp ((hge v).symm.trans hv)
        exact ⟨a.symm u, b.injective
          ((hfe _).trans ((congrArg di (a.apply_symm_apply u)).trans hu))⟩
      · rintro ⟨u, rfl⟩
        rw [hge, hfe]
        exact (hdids _).mpr ⟨a u, rfl⟩
    -- Transport the quotient-first convention across the two commuting squares.
    have hcard : Fintype.card (Fin d) = Module.finrank ℝ (Fin d → ℝ) := by
      simp only [Fintype.card_fin, Module.finrank_fin_fun]
    have hAt : Orientation.map (Fin d) a (oSrc.orientationAt x) =
        oSmoothZ.orientationAt (eDiff x) := by
      exact (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
        oSrc oSmoothZ (⇑eDiff) x (eDiff.mfderivToContinuousLinearEquiv (by simp) x)
        (Diffeomorph.mfderivToContinuousLinearEquiv_coe eDiff (by simp))).mp
        (TauCeti.Manifold.Orientation.isOrientationPreservingAt_map
          oSrc eDiff (by simp) hcard x)
    have hSrc : oSrc.orientationAt x = Orientation.reindex ℝ (Fin m → ℂ)
        (finCongr (by simp only [d, Module.finrank_fin_fun]; omega))
        (TauCeti.complexOrientation (Fin m → ℂ)) := by
      simp only [oSrc, TauCeti.Manifold.Orientation.orientationAt_reindex,
        TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation]
      rfl
    have hAmbAt : Orientation.map (Fin (2 * (m + 1))) b
        (Orientation.reindex ℝ (Fin (m + 1) → ℂ) (finCongr (by simp))
          (TauCeti.complexOrientation (Fin (m + 1) → ℂ))) =
        oSmoothM.orientationAt y :=
      hPhi.trans (hComplexOrientation y).symm
    haveI : FiniteDimensional ℂ (V.Fiber y) := VectorBundle.finiteDimensional ℂ ℂ V.Fiber y
    have hFiberC : Module.finrank ℂ (V.Fiber y) = 1 :=
      (t.continuousLinearEquivAt ℂ y ht).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)
    have hFiber : o y = Orientation.reindex ℝ (V.Fiber y)
        (finCongr (by rw [hFiberC])) (TauCeti.complexOrientation (V.Fiber y)) := by
      dsimp only [o]
      rw [VectorBundleOrientation.reindex_apply, VectorBundleOrientation.complex_apply,
        ← Orientation.reindex_trans]
      apply congrArg (fun e : Fin (2 * Module.finrank ℂ (V.Fiber y)) ≃ Fin (1 + 1) =>
        Orientation.reindex ℝ (V.Fiber y) e (TauCeti.complexOrientation (V.Fiber y)))
      ext i
      rfl
    let σ : Fin (2 * (m + 1)) ≃ Fin ((1 + 1) + d) := finCongr (by dsimp [d]; omega)
    let q := Orientation.reindex ℝ (Fin (m + 1) → ℂ) σ
      (Orientation.reindex ℝ (Fin (m + 1) → ℂ) (finCongr (by simp))
        (TauCeti.complexOrientation (Fin (m + 1) → ℂ)))
    let p := Orientation.reindex ℝ (V.Fiber y) (finCongr (by rw [hFiberC]))
      (TauCeti.complexOrientation (V.Fiber y))
    have hq : Orientation.map (Fin ((1 + 1) + d)) b q =
        Orientation.reindex ℝ (Fin (2 * (m + 1)) → ℝ) σ (oSmoothM.orientationAt y) := by
      simp only [q, Orientation.map_reindex, hAmbAt]
    have hrE : Module.finrank ℝ (Fin m → ℂ) = d := by
      rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]
      dsimp [d]
      omega
    have hrF : Module.finrank ℝ (V.Fiber y) = 1 + 1 := by
      rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, hFiberC]
    let fR := fC.restrictScalars ℝ
    let gR := gC.restrictScalars ℝ
    have hfR : Function.Injective fR := hfC
    have hgR : Function.Surjective gR := hgC
    have hexactR : Function.Exact fR gR := hexactC
    have hComplexKer := kerOrientationQuotientFirst_complex (m := m)
      (f := fC) (g := gC) hfC hexactC hgC (Module.finrank_fin_fun ℂ)
      (Module.finrank_fin_fun ℂ) hFiberC
    have hqC : kerOrientationQuotientFirst (f := fR) (g := gR) hfR hexactR hgR q p hrE hrF = oSrc.orientationAt x := by
      rw [hSrc]
      have hqIndex : q = Orientation.reindex ℝ (Fin (m + 1) → ℂ)
          (finCongr (by simp only [Module.finrank_fin_fun, d]; omega))
          (TauCeti.complexOrientation (Fin (m + 1) → ℂ)) := by
        simp only [q, ← Orientation.reindex_trans]
        congr 1 <;> ext i <;> rfl
      rw [hqIndex]
      exact hComplexKer
    have hmap : Orientation.map (Fin d) a
        (kerOrientationQuotientFirst (f := fR) (g := gR) hfR hexactR hgR q p hrE hrF) =
        kerOrientationQuotientFirst hdi hdids hds
          (Orientation.map _ b q) p (Module.finrank_fin_fun ℝ) hrF :=
      kerOrientationQuotientFirst_map_map a b hfR hexactR hgR hdi hdids hds
        (fun v => hfe v) (fun v => hge v) q p hrE hrF (Module.finrank_fin_fun ℝ)
    have hp : p = o y := hFiber.symm
    rw [hqC, hAt, hq, hp] at hmap
    exact hmap
  · exact hZPos
  · exact hZZero
  · constructor
    · exact hAmb
    · rw [← TauCeti.HomologicalOrientation.mapFundamentalClass_def oZ
        (Module.finrank_fin_fun ℝ) gC]
      exact hPushZ

end HodgeAtoms
