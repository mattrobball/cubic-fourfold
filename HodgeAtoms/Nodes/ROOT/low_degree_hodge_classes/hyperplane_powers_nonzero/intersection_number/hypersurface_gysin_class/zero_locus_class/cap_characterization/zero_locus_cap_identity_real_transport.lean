module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Parametric
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Orientation.Lift
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import Other.AlgebraicTopology.Singular.Cap.Naturality
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
public import HodgeConjecture.Lemmas.LinearAlgebra.ComplexOrientation
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization.complex_kernel_orientation
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic

import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.Embedding
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.NormalSpace
import SymplecticGeometry.Geometry.Manifold.Orientation.FundamentalClass
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import HodgeAtoms.Nodes.change.ker_orientation_quotient_first.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization.ambient_data
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization.zero_locus_data

public section

open CategoryTheory TopologicalSpace Bundle AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff Topology

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- The complex kernel orientation, read through the two real coordinate changes and
an arbitrary change of tangent coordinates on the source. -/
private theorem capNormal
    {C : Type} [AddCommGroup C] [Module ℂ C] [Module ℝ C] [IsScalarTower ℝ ℂ C]
    [FiniteDimensional ℂ C] [FiniteDimensional ℝ C]
    (hc : Module.finrank ℂ C = 1)
    (f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ)) (g : (Fin 5 → ℂ) →ₗ[ℂ] C)
    {i : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 10 → ℝ)} {s : (Fin 10 → ℝ) →ₗ[ℝ] C}
    (hi : Function.Injective i) (his : Function.Exact i s) (hs : Function.Surjective s)
    (d : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ)) :
    let B : (Fin 5 → ℂ) ≃L[ℝ] (Fin 10 → ℝ) :=
      ((Complex.piBasisOneI 5).reindex (finCongr (by ring))).equivFunL
    let A : (Fin 4 → ℂ) ≃L[ℝ] (Fin 8 → ℝ) :=
      ((Complex.piBasisOneI 4).reindex (finCongr (by ring))).equivFunL
    (∀ x, B (f x) = i (d (A x))) → (∀ y, g y = s (B y)) →
    Orientation.map (Fin 8) d (Pi.basisFun ℝ (Fin 8)).orientation =
      kerOrientationQuotientFirst (m := 8) (n := 1 + 1) hi his hs
        (Pi.basisFun ℝ (Fin 10)).orientation
        (Orientation.reindex ℝ C (finCongr (by rw [hc])) (TauCeti.complexOrientation C))
        (Module.finrank_fin_fun ℝ) (by rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, hc]) := by
  intro B A hfe hge
  let a := A.toLinearEquiv.trans d
  let b := B.toLinearEquiv
  have hf : Function.Injective f := by
    intro v w h
    exact a.injective (hi ((hfe v).symm.trans ((congrArg B h).trans (hfe w))))
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨v, hv⟩ := hs c
    exact ⟨B.symm v, (hge _).trans ((congrArg s (B.apply_symm_apply v)).trans hv)⟩
  have hfg : Function.Exact f g := by
    intro v
    constructor
    · intro hv
      obtain ⟨u, hu⟩ := (his (B v)).mp ((hge v).symm.trans hv)
      exact ⟨a.symm u, B.injective
        ((hfe _).trans ((congrArg i (a.apply_symm_apply u)).trans hu))⟩
    · rintro ⟨u, rfl⟩
      rw [hge, hfe]
      exact (his _).mpr ⟨a u, rfl⟩
  have hA : Orientation.map (Fin 8) A.toLinearEquiv
      (Orientation.reindex ℝ _ (finCongr (by simp)) (TauCeti.complexOrientation (Fin 4 → ℂ))) =
      (Pi.basisFun ℝ (Fin 8)).orientation := by
    obtain ⟨_, _, _, _, h, _⟩ := projectiveHyperplaneAmbientDataRealModel 3
    exact h
  have hB : Orientation.map (Fin 10) b
      (Orientation.reindex ℝ _ (finCongr (by simp)) (TauCeti.complexOrientation (Fin 5 → ℂ))) =
      (Pi.basisFun ℝ (Fin 10)).orientation := by
    obtain ⟨_, _, _, _, h, _⟩ := projectiveHyperplaneAmbientDataRealModel 4
    exact h
  have hK := kerOrientationQuotientFirst_complex (m := 4) (f := f) (g := g)
    hf hfg hg (Module.finrank_fin_fun ℂ) (Module.finrank_fin_fun ℂ) hc
  have hf' : Function.Injective (f.restrictScalars ℝ) := hf
  have hg' : Function.Surjective (g.restrictScalars ℝ) := hg
  have hfg' : Function.Exact (f.restrictScalars ℝ) (g.restrictScalars ℝ) := hfg
  have hdim : Module.finrank ℝ (Fin 4 → ℂ) = 8 := by
    rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]
  have hdimC : Module.finrank ℝ C = 1 + 1 := by
    rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, hc]
  let q := Orientation.reindex ℝ (Fin 5 → ℂ) (finCongr (by simp : 2 * Module.finrank ℂ
    (Fin 5 → ℂ) = 10)) (TauCeti.complexOrientation (Fin 5 → ℂ))
  let p := Orientation.reindex ℝ C (finCongr (by rw [hc] : 2 * Module.finrank ℂ C = 1 + 1))
    (TauCeti.complexOrientation C)
  have hm := Orientation.map_kerOfExact hf' hfg' hg' hi his hs a b (LinearEquiv.refl ℝ C)
    hfe hge (Orientation.reindex ℝ _
      (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin (1 + 1)) (Fin 8)).trans finSumFinEquiv)) q)
    p hdim hdimC
  rw [Orientation.map_reindex, Orientation.map_refl, Equiv.refl_apply,
    ← kerOrientationQuotientFirst_eq_kerOfExact, ← kerOrientationQuotientFirst_eq_kerOfExact] at hm
  have hk' : kerOrientationQuotientFirst hf' hfg' hg' q p hdim hdimC =
      Orientation.reindex ℝ _ (finCongr (by simp : 2 * Module.finrank ℂ (Fin 4 → ℂ) = 8))
        (TauCeti.complexOrientation (Fin 4 → ℂ)) := hK
  rw [hk', show Orientation.map (Fin 10) b q = _ from hB] at hm
  simpa only [a, Orientation.map_trans, Equiv.trans_apply, hA] using hm

/-- Real transport of the data of `zeroLocusCap_identity`: with the real models pinned by
`Complex.piBasisOneI`, the section, its regularity, the zero-locus embedding and its
normal-first orientation all read in the real coordinates of dimensions `10` and `8`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.zero_locus_cap_identity_real_transport"]
theorem zeroLocusCap_realTransport
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
    [ChartedSpace (Fin 5 → ℂ) M] [ChartedSpace (Fin 4 → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω M] [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω N]
    {L : M → Type} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, FiniteDimensional ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (Bundle.TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin 5 → ℂ)]
    (s : ContMDiffSection 𝓘(ℂ, Fin 5 → ℂ) ℂ ω L)
    (ι : TopCat.of N ⟶ TopCat.of M)
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω ι)
    (hzero : {z : M | s z = 0} = Set.range ι)
    (hreg : TauCeti.IsRegularSectionParameter (Fin 5 → ℂ) (Λ := Unit) (M := M) (B := M)
      (F := ℂ) (E := L) (fun z : M × Unit => z.1) (fun z : M × Unit => s z.1) ()) :
    let Phi5 : (Fin 5 → ℂ) ≃L[ℝ] (Fin 10 → ℝ) :=
      ((Complex.piBasisOneI 5).reindex (finCongr (by ring))).equivFunL
    let Phi4 : (Fin 4 → ℂ) ≃L[ℝ] (Fin 8 → ℝ) :=
      ((Complex.piBasisOneI 4).reindex (finCongr (by ring))).equivFunL
    letI : ChartedSpace (Fin 10 → ℝ) M := Phi5.toHomeomorph.chartedSpaceComp M
    letI : ChartedSpace (Fin 8 → ℝ) N := Phi4.toHomeomorph.chartedSpaceComp N
    ∃ (hManM : IsManifold 𝓘(ℝ, Fin 10 → ℝ) ∞ M)
      (hBundle : ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, Fin 10 → ℝ))
      (sR : ContMDiffSection 𝓘(ℝ, Fin 10 → ℝ) ℂ ∞ L)
      (hsR : ∀ x, sR x = s x)
      (hregR : TauCeti.IsRegularSectionParameter (Fin 10 → ℝ) (Λ := Unit) (M := M) (B := M)
        (F := ℂ) (E := L) (fun z : M × Unit => z.1) (fun z : M × Unit => sR z.1) ())
      (hManM1 : IsManifold 𝓘(ℝ, Fin 10 → ℝ) 1 M)
      (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 10 → ℝ) M (Fin 10))
      (hOM : ∀ x, oSmoothM.orientationAt x = (Pi.basisFun ℝ (Fin 10)).orientation)
      (hManN1 : IsManifold 𝓘(ℝ, Fin 8 → ℝ) 1 N)
      (oSmoothN : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 8 → ℝ) N (Fin 8))
      (hON : ∀ x, oSmoothN.orientationAt x = (Pi.basisFun ℝ (Fin 8)).orientation)
      (Z : Set M) (hZ : Z = {x : M | s x = 0})
      (e : N ≃ₜ ↥Z) (he : ∀ n, (e n : M) = ι n)
      (hchartZ : ChartedSpace (Fin (10 - (1 + 1)) → ℝ) ↥Z),
      letI := hchartZ
      ∃ (hManZ : IsManifold 𝓘(ℝ, Fin (10 - (1 + 1)) → ℝ) ∞ ↥Z)
        (iEmb : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (10 - (1 + 1)) → ℝ)
          𝓘(ℝ, Fin 10 → ℝ) ∞ ↥Z M)
        (hi : ∀ z : ↥Z, iEmb z = (z : M))
        (hKer : ∀ z : ↥Z,
          iEmb.isImmersion.tangentRange z (by simp) =
            LinearMap.ker (TauCeti.sectionLinearization (F := ℂ)
              𝓘(ℝ, Fin 10 → ℝ) (fun y : M => y) (fun y => (sR y : L y)) (iEmb z)).toLinearMap)
        (hManZ1 : IsManifold 𝓘(ℝ, Fin (10 - (1 + 1)) → ℝ) 1 ↥Z)
        (hCompactZ : CompactSpace ↥Z)
        (oSmoothZ : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (10 - (1 + 1)) → ℝ) ↥Z
          (Fin (10 - (1 + 1))))
        (hNormalFirst : ∀ z : ↥Z,
          let ds := (TauCeti.sectionLinearization (F := ℂ)
            𝓘(ℝ, Fin 10 → ℝ) (fun y : M => y) (fun y => (sR y : L y)) (iEmb z)).toLinearMap
          let di := (mfderiv 𝓘(ℝ, Fin (10 - (1 + 1)) → ℝ)
            𝓘(ℝ, Fin 10 → ℝ) iEmb z).toLinearMap
          have hi' : Function.Injective di :=
            (iEmb.isImmersion.isDiffImmersionAt (by simp) z).mfderiv_injective
          have hexact : Function.Exact di ds := LinearMap.exact_iff.mpr (hKer z).symm
          have hsurj : Function.Surjective ds := by
            apply (TauCeti.isRegularSectionParameter_iff.mp hregR) (iEmb z)
            change sR (iEmb z) = 0
            rw [hsR (iEmb z), hi z]
            exact (Set.ext_iff.mp hZ (z : M)).mp z.property
          oSmoothZ.orientationAt z =
            kerOrientationQuotientFirst hi' hexact hsurj
              (Orientation.reindex ℝ _ (finCongr (by omega : 10 = (1 + 1) + (10 - (1 + 1))))
                (oSmoothM.orientationAt (iEmb z)))
              (((TauCeti.VectorBundleOrientation.complex ℂ L).reindex
                (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))) (iEmb z))
              (Module.finrank_fin_fun ℝ)
              (((trivializationAt ℂ L (iEmb z)).continuousLinearEquivAt ℝ (iEmb z)
                (FiberBundle.mem_baseSet_trivializationAt' (iEmb z))).toLinearEquiv.finrank_eq.trans
                  Complex.finrank_real_complex))
        ,
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 8).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map
              (TopCat.ofHom (⟨e, e.continuous⟩ : C(N, ↥Z)))).hom
              ((Eq.mp
                (congrArg (TauCeti.HomologicalOrientation N (Fin 8 → ℝ))
                  (by omega : (8 - 1) + 1 = 8))
                ((oSmoothN.reindex (finCongr (by omega : 8 = (8 - 1) + 1))).toHomologicalOrientation
                  ((Module.finrank_fin_fun ℝ).trans (by omega : 8 = (8 - 1) + 1)))).fundamentalClass
                (Module.finrank_fin_fun ℝ)) =
            (Eq.mp
              (congrArg (TauCeti.HomologicalOrientation ↥Z (Fin (10 - (1 + 1)) → ℝ))
                (by omega : ((10 - (1 + 1)) - 1) + 1 = 10 - (1 + 1)))
              ((oSmoothZ.reindex (finCongr (by omega :
                  10 - (1 + 1) = ((10 - (1 + 1)) - 1) + 1))).toHomologicalOrientation
                ((Module.finrank_fin_fun ℝ).trans (by omega :
                  10 - (1 + 1) = ((10 - (1 + 1)) - 1) + 1)))).fundamentalClass
              (Module.finrank_fin_fun ℝ) := by
  intro Phi5 Phi4
  -- Pin real ChartedSpace first so IsManifold types elaborate.
  let _ : ChartedSpace (Fin 10 → ℝ) M := Phi5.toHomeomorph.chartedSpaceComp M
  let _ : ChartedSpace (Fin 8 → ℝ) N := Phi4.toHomeomorph.chartedSpaceComp N
  -- Real manifolds on complex charts, then CLE.toDiffeomorph (C^∞) chart transport.
  have hManM_C : IsManifold 𝓘(ℝ, Fin 5 → ℂ) ω M := IsManifold.restrictScalars ℝ (by assumption)
  have hManN_C : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ω N := IsManifold.restrictScalars ℝ (by assumption)
  have hManM : IsManifold 𝓘(ℝ, Fin 10 → ℝ) ∞ M := by
    have := hManM_C
    have := IsManifold.of_le (le_top : (∞ : ℕ∞ω) ≤ ω) (I := 𝓘(ℝ, Fin 5 → ℂ)) (M := M)
    exact Phi5.toDiffeomorph.isManifold_chartedSpaceComp M
  have hManN : IsManifold 𝓘(ℝ, Fin 8 → ℝ) ∞ N := by
    have := hManN_C
    have := IsManifold.of_le (le_top : (∞ : ℕ∞ω) ≤ ω) (I := 𝓘(ℝ, Fin 4 → ℂ)) (M := N)
    exact Phi4.toDiffeomorph.isManifold_chartedSpaceComp N
  have := hManM
  have := hManN
  -- IsManifold ∞ + LEInfty 1 gives IsManifold 1 by instance.
  have hManM1 : IsManifold 𝓘(ℝ, Fin 10 → ℝ) 1 M := inferInstance
  have hManN1 : IsManifold 𝓘(ℝ, Fin 8 → ℝ) 1 N := inferInstance
  -- In real coordinates each complex transition is conjugated by a fixed
  -- linear equivalence, preserving the sign of its determinant.
  have hOP {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (Φ : E ≃L[ℝ] F) {f : E → E} {s : Set E}
      (hf : TauCeti.OrientationPreservingOn 𝓘(ℝ, E) f s) :
      TauCeti.OrientationPreservingOn 𝓘(ℝ, F) (Φ ∘ f ∘ Φ.symm) (Φ '' s) := by
    have hcoordE (g : E → E) : 𝓘(ℝ, E) ∘ g ∘ 𝓘(ℝ, E).symm = g := by
      ext z; simp
    have hcoordF (g : F → F) : 𝓘(ℝ, F) ∘ g ∘ 𝓘(ℝ, F).symm = g := by
      ext z; simp
    have hrangeE : Set.range (𝓘(ℝ, E) : E → E) = Set.univ := by simp
    have hrangeF : Set.range (𝓘(ℝ, F) : F → F) = Set.univ := by simp
    rw [TauCeti.orientationPreservingOn_iff] at hf ⊢
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    -- Reduce hf off modelWithCornersSelf to plain DifferentiableWithinAt+fderiv on univ.
    have hf' : DifferentiableWithinAt ℝ f Set.univ x ∧
        0 < LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) := by
      have := hf x hx
      -- Apply function equalities before unfolding I = id (which would break the match).
      rw [hcoordE f, hrangeE, fderivWithin_univ] at this
      simpa [modelWithCornersSelf_coe] using this
    obtain ⟨hd, hdet⟩ := hf'
    -- Same reduction on the goal side (rw before unfolding I).
    rw [hcoordF (Φ ∘ f ∘ Φ.symm), hrangeF, fderivWithin_univ]
    simp only [modelWithCornersSelf_coe]
    have hd' : DifferentiableWithinAt ℝ (Φ ∘ f ∘ Φ.symm) Set.univ (Φ x) :=
      (Φ.comp_differentiableWithinAt_iff).2
        ((Φ.symm.comp_right_differentiableWithinAt_iff (s := Set.univ)).2
          (by simpa [Φ.symm_apply_apply] using hd))
    refine ⟨hd', ?_⟩
    simp only [id_eq]
    have hfd :
        fderiv ℝ (Φ ∘ f ∘ Φ.symm) (Φ x) =
          (Φ : E →L[ℝ] F).comp ((fderiv ℝ f x).comp (Φ.symm : F →L[ℝ] E)) := by
      rw [Φ.comp_fderiv, Φ.symm.comp_right_fderiv, Φ.symm_apply_apply]
    rw [hfd]
    change 0 < LinearMap.det
      ((Φ.toLinearEquiv : E →ₗ[ℝ] F) ∘ₗ
        (fderiv ℝ f x : E →ₗ[ℝ] E) ∘ₗ
        (Φ.toLinearEquiv.symm : F →ₗ[ℝ] E))
    rw [LinearMap.det_conj]
    exact hdet
  have hconj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (Φ : E ≃L[ℝ] F) {e : OpenPartialHomeomorph E E}
      (he : e ∈ TauCeti.orientationPreservingGroupoid 𝓘(ℝ, E)) :
      Φ.toHomeomorph.toOpenPartialHomeomorph.symm ≫ₕ
        (e ≫ₕ Φ.toHomeomorph.toOpenPartialHomeomorph) ∈
        TauCeti.orientationPreservingGroupoid 𝓘(ℝ, F) := by
    rw [TauCeti.mem_orientationPreservingGroupoid_iff] at he ⊢
    obtain ⟨heFwd, heInv⟩ := he
    let Φh := Φ.toHomeomorph.toOpenPartialHomeomorph
    have hsrc : (Φh.symm ≫ₕ (e ≫ₕ Φh)).source = Φ '' e.source := by
      change (Φ.toHomeomorph.toOpenPartialHomeomorph.symm ≫ₕ
          (e ≫ₕ Φ.toHomeomorph.toOpenPartialHomeomorph)).source = Φ '' e.source
      simp [Set.preimage_univ,
        ← ContinuousLinearEquiv.image_eq_preimage_symm]
    have htgt : (Φh.symm ≫ₕ (e ≫ₕ Φh)).target = Φ '' e.target := by
      change (Φ.toHomeomorph.toOpenPartialHomeomorph.symm ≫ₕ
          (e ≫ₕ Φ.toHomeomorph.toOpenPartialHomeomorph)).target = Φ '' e.target
      simp [Set.preimage_univ,
        ← ContinuousLinearEquiv.image_eq_preimage_symm]
    have hfun : Set.EqOn (⇑(Φh.symm ≫ₕ (e ≫ₕ Φh))) (Φ ∘ e ∘ Φ.symm) (Φ '' e.source) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      change (Φ.toHomeomorph.toOpenPartialHomeomorph.symm ≫ₕ
          (e ≫ₕ Φ.toHomeomorph.toOpenPartialHomeomorph)) (Φ x) = Φ (e (Φ.symm (Φ x)))
      simp [OpenPartialHomeomorph.coe_trans]
    have hfunInv :
        Set.EqOn (⇑(Φh.symm ≫ₕ (e ≫ₕ Φh)).symm) (Φ ∘ e.symm ∘ Φ.symm) (Φ '' e.target) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      change (Φ.toHomeomorph.toOpenPartialHomeomorph.symm ≫ₕ
          (e ≫ₕ Φ.toHomeomorph.toOpenPartialHomeomorph)).symm (Φ x) =
        Φ (e.symm (Φ.symm (Φ x)))
      simp [OpenPartialHomeomorph.coe_trans_symm]
    have hopenS : IsOpen (Φ '' e.source) := Φ.isOpenMap _ e.open_source
    have hopenT : IsOpen (Φ '' e.target) := Φ.isOpenMap _ e.open_target
    refine ⟨?_, ?_⟩
    · rw [hsrc]
      exact (hOP Φ heFwd).congr hopenS fun y hy => (hfun hy).symm
    · rw [htgt]
      exact (hOP Φ heInv).congr hopenT fun y hy => (hfunInv hy).symm
  -- of_complex on complex charts, then CLE conjugacy for Fin10 / Fin8.
  have : IsManifold 𝓘(ℂ, Fin 5 → ℂ) 1 M :=
    IsManifold.of_le (le_top : (1 : ℕ∞ω) ≤ ω) (I := 𝓘(ℂ, Fin 5 → ℂ)) (M := M)
  have : IsManifold 𝓘(ℂ, Fin 4 → ℂ) 1 N :=
    IsManifold.of_le (le_top : (1 : ℕ∞ω) ≤ ω) (I := 𝓘(ℂ, Fin 4 → ℂ)) (M := N)
  have : HasGroupoid M (TauCeti.orientationPreservingGroupoid 𝓘(ℝ, Fin 5 → ℂ)) :=
    TauCeti.hasGroupoid_orientationPreservingGroupoid_of_complex
  have : HasGroupoid N (TauCeti.orientationPreservingGroupoid 𝓘(ℝ, Fin 4 → ℂ)) :=
    TauCeti.hasGroupoid_orientationPreservingGroupoid_of_complex
  have hGroupM : HasGroupoid M (TauCeti.orientationPreservingGroupoid 𝓘(ℝ, Fin 10 → ℝ)) := by
    refine ⟨?_⟩
    intro e e' he he'
    rw [Phi5.toHomeomorph.atlas_chartedSpaceComp M] at he he'
    obtain ⟨c, hc, rfl⟩ := he
    obtain ⟨c', hc', rfl⟩ := he'
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc c.symm]
    exact hconj Phi5 (HasGroupoid.compatible hc hc')
  have hGroupN : HasGroupoid N (TauCeti.orientationPreservingGroupoid 𝓘(ℝ, Fin 8 → ℝ)) := by
    refine ⟨?_⟩
    intro e e' he he'
    rw [Phi4.toHomeomorph.atlas_chartedSpaceComp N] at he he'
    obtain ⟨c, hc, rfl⟩ := he
    obtain ⟨c', hc', rfl⟩ := he'
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc c.symm]
    exact hconj Phi4 (HasGroupoid.compatible hc hc')
  have := hGroupM
  have := hGroupN
  let oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 10 → ℝ) M (Fin 10) :=
    TauCeti.Manifold.Orientation.mk
      (TauCeti.Manifold.OrientationLift.ofHasGroupoid
        (Pi.basisFun ℝ (Fin 10)).orientation (by simp))
  let oSmoothN : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 8 → ℝ) N (Fin 8) :=
    TauCeti.Manifold.Orientation.mk
      (TauCeti.Manifold.OrientationLift.ofHasGroupoid
        (Pi.basisFun ℝ (Fin 8)).orientation (by simp))
  have hOM : ∀ x, oSmoothM.orientationAt x = (Pi.basisFun ℝ (Fin 10)).orientation := by
    intro x
    rw [TauCeti.Manifold.Orientation.orientationAt_mk]
    exact TauCeti.Manifold.OrientationLift.orientationAt_ofHasGroupoid _ _ x
  have hON : ∀ x, oSmoothN.orientationAt x = (Pi.basisFun ℝ (Fin 8)).orientation := by
    intro x
    rw [TauCeti.Manifold.Orientation.orientationAt_mk]
    exact TauCeti.Manifold.OrientationLift.orientationAt_ofHasGroupoid _ _ x
  -- Bundle: complex ContMDiffVectorBundle → real on Fin5→ℂ → transport by Phi5 chartedSpaceComp.
  have hBundle5 : ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, Fin 5 → ℂ) := by
    have hω : ContMDiffVectorBundle ω ℂ L 𝓘(ℝ, Fin 5 → ℂ) := by
      -- Use ambient VectorBundle ℝ ℂ L; restrictScalars_modelWithCornersSelf seals via letI.
      let _ := VectorBundle.restrictScalars ℝ ℂ ℂ L
      exact ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf (𝕜 := ℝ)
        (by assumption : ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin 5 → ℂ))
    exact ContMDiffVectorBundle.of_le (le_top : (∞ : ℕ∞ω) ≤ ω) (h := hω)
  let Ψ := Phi5.toDiffeomorph.chartedSpaceCompDiffeomorph M
  have hΨ : (Ψ : M → M) = id := Diffeomorph.coe_chartedSpaceCompDiffeomorph _ _
  have hΨ' : (Ψ.symm : M → M) = id := Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm _ _
  have hId : ContMDiff 𝓘(ℝ, Fin 10 → ℝ) 𝓘(ℝ, Fin 5 → ℂ) ∞ (id : M → M) :=
    hΨ ▸ Ψ.contMDiff
  have hBundle : ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, Fin 10 → ℝ) := by
    refine ⟨fun t t' _ _ => ?_⟩
    have hold : ContMDiffOn 𝓘(ℝ, Fin 5 → ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
        (fun b : M => (t.coordChangeL ℝ t' b : ℂ →L[ℝ] ℂ)) (t.baseSet ∩ t'.baseSet) :=
      hBundle5.contMDiffOn_coordChangeL t t'
    exact hold.comp hId.contMDiffOn (Set.mapsTo_id _)
  have hSec : ContMDiff 𝓘(ℝ, Fin 10 → ℝ)
      (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun y : M => Bundle.TotalSpace.mk' ℂ (E := L) y (s y)) := by
    intro y
    rw [Bundle.contMDiffAt_section_iff]
    have hold := (Bundle.contMDiffAt_section_iff (s := fun z => s z) y).mp (s.contMDiff y)
    have holdR := ContMDiffAt.restrictScalars' ℝ hold
    exact (holdR.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)).comp_of_eq (hId y) rfl
  let sR : ContMDiffSection 𝓘(ℝ, Fin 10 → ℝ) ℂ ∞ L := ⟨s, hSec⟩
  have hCompare (y : M) (v : Fin 5 → ℂ) :
      TauCeti.sectionLinearization (F := ℂ) 𝓘(ℝ, Fin 5 → ℂ) id (fun z => s z) y v =
        TauCeti.sectionLinearization (F := ℂ) 𝓘(ℝ, Fin 10 → ℝ) id (fun z => sR z) y (Phi5 v) := by
    have hd := (hasMFDerivAt_chartedSpaceComp_id Phi5.toHomeomorph Phi5 (fun v => rfl) y).1
    have hcomp := TauCeti.sectionLinearization_comp (b := (id : M → M))
      (s := fun z => sR z) (g := id) (y := y) (F := ℂ) hd.mdifferentiableAt
      (((Bundle.contMDiffAt_section_iff y).mp (hSec y)).mdifferentiableAt (by simp))
    rw [hd.mfderiv] at hcomp
    exact DFunLike.congr_fun hcomp v
  have hsurj (y : M) (hy : sR y = 0) : Function.Surjective
      (TauCeti.sectionLinearization (F := ℂ) 𝓘(ℝ, Fin 10 → ℝ) id (fun z => sR z) y) := by
    intro v
    obtain ⟨w, hw⟩ := (TauCeti.isRegularSectionParameter_iff.mp hreg) y hy v
    exact ⟨Phi5 w, (hCompare y w).symm.trans hw⟩
  have hregR : TauCeti.IsRegularSectionParameter (Fin 10 → ℝ) (Λ := Unit) (M := M) (B := M)
      (F := ℂ) (E := L) (fun z : M × Unit => z.1) (fun z => sR z.1) () :=
    TauCeti.isRegularSectionParameter_iff.mpr hsurj
  let Z := {x : M | sR x = 0}
  have hZ : Z = Set.range ι := hzero
  have hm : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hE : Module.finrank ℝ (Fin 8 → ℝ) + Module.finrank ℝ ℂ =
      Module.finrank ℝ (Fin 10 → ℝ) := by simp [Complex.finrank_real_complex]
  let hchartZ : ChartedSpace (Fin 8 → ℝ) ↥Z :=
    SymplecticGeometry.transverseZeroSetChartedSpace hm hSec hsurj hE
  have hManZ : IsManifold 𝓘(ℝ, Fin 8 → ℝ) ∞ ↥Z :=
    SymplecticGeometry.isManifold_transverseZeroSet hm hSec hsurj hE
  have hCompactZ : CompactSpace ↥Z :=
    isCompact_iff_compactSpace.mp (hZ.symm ▸ isCompact_range ι.hom.continuous)
  let iEmb : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin 8 → ℝ) 𝓘(ℝ, Fin 10 → ℝ) ∞ ↥Z M :=
    TauCeti.SmoothEmbedding.ofTransverseSection hm hSec hsurj hE
  have hi (z : ↥Z) : iEmb z = (z : M) :=
    congrFun (TauCeti.SmoothEmbedding.coe_ofTransverseSection hm hSec hsurj hE) z
  have hKer (z : ↥Z) : iEmb.isImmersion.tangentRange z hm =
      LinearMap.ker (TauCeti.sectionLinearization (F := ℂ) 𝓘(ℝ, Fin 10 → ℝ)
        id (fun u => sR u) (iEmb z)).toLinearMap :=
    TauCeti.SmoothEmbedding.tangentRange_ofTransverseSection hm hSec hsurj hE z
  have : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ N := IsManifold.of_le le_top
  have : IsManifold 𝓘(ℝ, Fin 5 → ℂ) ∞ M := IsManifold.of_le le_top
  have hj : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 10 → ℝ) ∞ (ι : N → M) := by
    have hj₀ : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) ∞ (ι : N → M) :=
      (hι.restrictScalars ℝ le_top).of_le le_top
    have := Phi5.toDiffeomorph.isManifold_chartedSpaceComp M
    have hj₁ : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 10 → ℝ) ∞
        (Ψ.symm ∘ (ι : N → M)) := Ψ.symm.isSmoothEmbedding_comp (by simp) hj₀
    rwa [hΨ', Function.id_comp] at hj₁
  have hrange : Set.range (ι : N → M) = Set.range (iEmb : ↥Z → M) := by
    rw [← hZ, show (iEmb : ↥Z → M) = Subtype.val from funext hi, Subtype.range_val]
  obtain ⟨δ, hδ⟩ := Manifold.IsSmoothEmbedding.exists_diffeomorph_of_range_eq
    hj iEmb.isSmoothEmbedding hrange
  let e : N ≃ₘ^∞⟮𝓘(ℝ, Fin 8 → ℝ), 𝓘(ℝ, Fin 8 → ℝ)⟯ ↥Z :=
    (Phi4.toDiffeomorph.chartedSpaceCompDiffeomorph N).trans δ
  have hje (x : N) : iEmb (e x) = ι x := by
    let D := Phi4.toDiffeomorph.chartedSpaceCompDiffeomorph N
    have hD : D x = x := congrFun (Diffeomorph.coe_chartedSpaceCompDiffeomorph
      Phi4.toDiffeomorph N) x
    have he : e x = δ x := (congrFun (Diffeomorph.coe_trans D δ) x).trans (congrArg δ hD)
    exact (congrArg iEmb he).trans (hδ x)
  let oZ := oSmoothN.map e hm (by simp)
  refine ⟨hManM, hBundle, sR, fun _ => rfl, hregR, hManM1, oSmoothM, hOM,
    hManN1, oSmoothN, hON, Z, rfl, e.toHomeomorph, fun x => (hi (e x)).symm.trans (hje x),
    hchartZ, hManZ, iEmb, hi, hKer, inferInstance, hCompactZ, oZ, ?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    let y := iEmb (e x)
    let f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) :=
      (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) (ι : N → M) x).toLinearMap
    let t := trivializationAt ℂ L y
    have ht : y ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
    let coord : M → ℂ := fun u => (t ⟨u, s u⟩).2
    let g : (Fin 5 → ℂ) →ₗ[ℂ] L y :=
      (t.symmL ℂ y).toLinearMap.comp (mfderiv 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, ℂ) coord y).toLinearMap
    let di : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 10 → ℝ) :=
      (mfderiv 𝓘(ℝ, Fin 8 → ℝ) 𝓘(ℝ, Fin 10 → ℝ) (iEmb : ↥Z → M) (e x)).toLinearMap
    let ds : (Fin 10 → ℝ) →ₗ[ℝ] L y :=
      (TauCeti.sectionLinearization (F := ℂ) 𝓘(ℝ, Fin 10 → ℝ) id (fun u => sR u) y).toLinearMap
    have hdi : Function.Injective di :=
      (iEmb.isImmersion.isDiffImmersionAt hm (e x)).mfderiv_injective
    have hdids : Function.Exact di ds := LinearMap.exact_iff.mpr (hKer (e x)).symm
    have hds : Function.Surjective ds := hsurj y (by
      change sR (iEmb (e x)) = 0
      rw [hi]
      exact (e x).property)
    let d : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) :=
      (e.mfderivToContinuousLinearEquiv hm x).toLinearEquiv
    have hfe (v : Fin 4 → ℂ) : Phi5 (f v) = di (d (Phi4 v)) := by
      have hjC : MDifferentiableAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) (ι : N → M) x :=
        hι.contMDiff.mdifferentiableAt (by simp)
      have hjR : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (ι : N → M) x := by
        simpa only [modelWithCornersSelf_restrictScalars] using hjC.restrictScalars ℝ
      have left := (((hasMFDerivAt_chartedSpaceComp_id Phi5.toHomeomorph Phi5
        (fun v => rfl) (ι x)).1).comp x hjR.hasMFDerivAt).mfderiv
      have hd₁ := (e.contMDiff.mdifferentiableAt hm (x := x)).hasMFDerivAt
      have hd₂ := (iEmb.contMDiff.mdifferentiableAt hm (x := e x)).hasMFDerivAt
      have right := ((hd₂.comp x hd₁).comp x
        ((hasMFDerivAt_chartedSpaceComp_id Phi4.toHomeomorph Phi4 (fun v => rfl) x).1)).mfderiv
      rw [Function.comp_id, show (iEmb : ↥Z → M) ∘ e = (ι : N → M) from funext hje] at right
      have hdv : d (Phi4 v) = mfderiv 𝓘(ℝ, Fin 8 → ℝ) 𝓘(ℝ, Fin 8 → ℝ) e x (Phi4 v) :=
        DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe (x := x) e hm) _
      rw [hdv]
      exact (congrArg Phi5 (hjC.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).symm).trans
        ((DFunLike.congr_fun left v).symm.trans (DFunLike.congr_fun right v))
    have hge (v : Fin 5 → ℂ) : g v = ds (Phi5 v) := by
      have hd : MDifferentiableAt 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, ℂ) coord y :=
        ((Bundle.contMDiffAt_section_iff y).mp (s.contMDiff y)).mdifferentiableAt (by simp)
      refine Eq.trans ?_ (hCompare y v)
      have hv : mvfderiv 𝓘(ℝ, Fin 5 → ℂ) coord y v =
          mfderiv 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, ℂ) coord y v :=
        (mvfderiv_apply_eq_mfderiv_apply coord y v).trans
          (hd.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v)
      rw [TauCeti.sectionLinearization_def]
      change t.symmL ℂ y (mfderiv 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, ℂ) coord y v) =
        t.symmL ℝ y (mvfderiv 𝓘(ℝ, Fin 5 → ℂ) coord y v)
      let w : ℂ := mfderiv 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, ℂ) coord y v
      have hw : t.symmL ℂ y w = t.symmL ℝ y w :=
        (Trivialization.symmL_apply (R := ℂ) t ht w).trans
          (Trivialization.symmL_apply (R := ℝ) t ht w).symm
      exact hw.trans (congrArg (t.symmL ℝ y) hv.symm)
    have hAt : Orientation.map (Fin 8) d (oSmoothN.orientationAt x) = oZ.orientationAt (e x) :=
      (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
        oSmoothN oZ (⇑e) x (e.mfderivToContinuousLinearEquiv hm x)
        (Diffeomorph.mfderivToContinuousLinearEquiv_coe e hm)).mp
        (TauCeti.Manifold.Orientation.isOrientationPreservingAt_map oSmoothN e hm (by simp) x)
    have hc : Module.finrank ℂ (L y) = 1 :=
      (t.continuousLinearEquivAt ℂ y ht).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)
    have hFiber : ((TauCeti.VectorBundleOrientation.complex ℂ L).reindex
        (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))) y =
        Orientation.reindex ℝ _ (finCongr (by rw [hc])) (TauCeti.complexOrientation (L y)) := by
      rw [TauCeti.VectorBundleOrientation.reindex_apply, TauCeti.VectorBundleOrientation.complex_apply,
        ← Orientation.reindex_trans]
      congr 1 <;> ext j <;> rfl
    have hNormal := capNormal hc f g hdi hdids hds d hfe hge
    rw [← hON x, ← hOM y, ← hFiber] at hNormal
    refine hAt.symm.trans ?_
    simp only [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply]
    exact hNormal
  · have h := TauCeti.Manifold.Orientation.mapFundamentalClass_toHomologicalOrientation_map
      (n := 7) (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ) oSmoothN e hm
    rw [TauCeti.HomologicalOrientation.mapFundamentalClass_def] at h
    simp only [finCongr_refl,
      TauCeti.Manifold.Orientation.reindex_refl]
    exact h

end HodgeAtoms
