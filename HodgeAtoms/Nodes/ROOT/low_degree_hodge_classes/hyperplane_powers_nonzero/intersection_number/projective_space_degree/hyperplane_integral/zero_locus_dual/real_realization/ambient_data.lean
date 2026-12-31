module

meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Parametric
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import HodgeConjecture.Lemmas.LinearAlgebra.ComplexOrientation
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization.coordinate_section_regular

public section

open TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)

@[blueprint "real_realization_ambient_data"]
theorem projectiveHyperplaneAmbientData (m : ℕ) :
    let V := Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1
    letI : VectorBundle ℝ ℂ V.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ V.Fiber
    haveI : ∀ x, FiniteDimensional ℝ (V.Fiber x) := fun _ =>
      inferInstanceAs (FiniteDimensional ℝ ℂ)
    IsManifold 𝓘(ℝ, Fin (m + 1) → ℂ) ∞ (CP (m + 1)) ∧
      ContMDiffVectorBundle ∞ ℂ V.Fiber 𝓘(ℝ, Fin (m + 1) → ℂ) ∧
      (∀ x, (TauCeti.complexManifoldOrientation (Fin (m + 1) → ℂ)
          (CP (m + 1))).orientationAt x =
        TauCeti.complexOrientation (Fin (m + 1) → ℂ)) ∧
      ContMDiff 𝓘(ℝ, Fin (m + 1) → ℂ)
        (𝓘(ℝ, Fin (m + 1) → ℂ).prod (modelWithCornersSelf ℝ ℂ)) ∞
        (fun x => Bundle.TotalSpace.mk' ℂ (E := V.Fiber) x
          (Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
            (MvPolynomial.X (Fin.last (m + 1))) x)) ∧
      TauCeti.IsRegularSectionParameter (X := Fin (m + 1) → ℂ) (Λ := Unit)
        (M := (CP (m + 1))) (B := (CP (m + 1))) (F := ℂ) (E := V.Fiber)
        (fun z : (CP (m + 1)) × Unit => z.1)
        (fun z => Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
          (MvPolynomial.X (Fin.last (m + 1))) z.1) () := by
  refine ⟨inferInstance, ?_, ?_, ?_, coordinateHyperplaneSection_regular m⟩
  · have hω : ContMDiffVectorBundle ω ℂ
        (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1).Fiber
        𝓘(ℂ, Fin (m + 1) → ℂ) := inferInstance
    haveI : VectorBundle ℝ ℂ (Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1).Fiber :=
      VectorBundle.restrictScalars ℝ ℂ ℂ _
    haveI hωR := ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ hω
    exact ContMDiffVectorBundle.of_le le_top
  · intro x
    rw [TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation]
  · have hP : (MvPolynomial.X (Fin.last (m + 1)) :
        MvPolynomial (Fin (m + 2)) ℂ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℂ (Fin.last (m + 1))
    have hℂ := Projectivization.contMDiff_homogeneousSection hP ω
    have hR := hℂ.restrictScalars ℝ
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars]
      using hR.of_le le_top

/-- Smooth ambient data on projective space of lines in `Fin (m+2) → ℂ`, with its standard
complex affine charts modeled on `Fin (m+1) → ℂ` and transported to real coordinates by the
orientation-preserving reindexed `Complex.piBasisOneI` equivalence. -/
@[blueprint "real_realization_ambient_real_model"]
theorem projectiveHyperplaneAmbientDataRealModel (m : ℕ) :
    let P := Projectivization ℂ (Fin (m + 2) → ℂ)
    let V := Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1
    letI : VectorBundle ℝ ℂ V.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ V.Fiber
    haveI : ∀ x, FiniteDimensional ℝ (V.Fiber x) := fun _ =>
      inferInstanceAs (FiniteDimensional ℝ ℂ)
    let Phi : (Fin (m + 1) → ℂ) ≃L[ℝ] (Fin (2 * (m + 1)) → ℝ) :=
      ((Complex.piBasisOneI (m + 1)).reindex (finCongr (by ring))).equivFunL
    let e := Phi.toHomeomorph.chartedSpaceComp P
    letI : ChartedSpace (Fin (2 * (m + 1)) → ℝ) P := e
    ∃ (_ : IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ∞ P)
      (_ : ContMDiffVectorBundle ∞ ℂ V.Fiber 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ))
      (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) P
        (Fin (2 * (m + 1))))
      (hComplexOrientation : ∀ x,
        oSmoothM.orientationAt x = (Pi.basisFun ℝ (Fin (2 * (m + 1)))).orientation)
      (hPhi : Orientation.map (Fin (2 * (m + 1))) Phi.toLinearEquiv
        (Orientation.reindex ℝ _ (finCongr (by simp)) (TauCeti.complexOrientation (Fin (m + 1) → ℂ))) =
        (Pi.basisFun ℝ (Fin (2 * (m + 1)))).orientation)
      (s : ContMDiffSection 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ℂ ∞ V.Fiber)
      (hreg : TauCeti.IsRegularSectionParameter (X := Fin (2 * (m + 1)) → ℝ) (Λ := Unit)
        (M := P) (B := P) (F := ℂ) (E := V.Fiber)
        (fun z : P × Unit => z.1) (fun z => s z.1) ()),
      ∀ x, s x = Projectivization.homogeneousSection (𝕜 := ℂ) (n := m + 1) 1
        (MvPolynomial.X (Fin.last (m + 1))) x := by
  intro P V Phi e
  haveI : VectorBundle ℝ ℂ V.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ V.Fiber
  haveI : ∀ x, FiniteDimensional ℝ (V.Fiber x) :=
    fun _ => inferInstanceAs (FiniteDimensional ℝ ℂ)
  obtain ⟨hMan, hVB, hOri, hSec, hReg⟩ := projectiveHyperplaneAmbientData m
  haveI := hMan
  let PhiD : (Fin (m + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)⟯
      (Fin (2 * (m + 1)) → ℝ) := Phi.toDiffeomorph
  let Psi := PhiD.chartedSpaceCompDiffeomorph P
  have hPsi : ∀ x : P, Psi x = x :=
    fun x => congrFun (Diffeomorph.coe_chartedSpaceCompDiffeomorph PhiD P) x
  have hPsiFun : (Psi : P → P) = id := funext hPsi
  have hManNew : IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ∞ P :=
    PhiD.isManifold_chartedSpaceComp P
  haveI := hManNew
  -- The preferred chart in the transported atlas.
  have hchart : ∀ x : P, chartAt (Fin (2 * (m + 1)) → ℝ) x =
      chartAt (Fin (m + 1) → ℂ) x ≫ₕ Phi.toHomeomorph.toOpenPartialHomeomorph :=
    fun x => Homeomorph.chartAt_chartedSpaceComp Phi.toHomeomorph x
  -- The derivative of the identity diffeomorphism between the two atlases is `Phi.symm`.
  have hmfderivPsi : ∀ x : P,
      mfderiv 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℂ) Psi x =
        (Phi.symm : (Fin (2 * (m + 1)) → ℝ) →L[ℝ] (Fin (m + 1) → ℂ)) := by
    intro x
    have hcomp : ∀ v ∈ (extChartAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) x).target,
        writtenInExtChartAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℂ) x Psi v =
          Phi.symm v := by
      intro v hv
      have hv' : Phi.symm v ∈ (chartAt (Fin (m + 1) → ℂ) x).target := by
        have hv2 : v ∈ (chartAt (Fin (2 * (m + 1)) → ℝ) x).target := by
          simpa only [extChartAt_target, ModelWithCorners.range_eq_univ, Set.univ_inter,
            Set.inter_univ, modelWithCornersSelf_coe_symm, Set.preimage_id] using hv
        rw [hchart x, OpenPartialHomeomorph.trans_target] at hv2
        obtain ⟨-, hv'⟩ := hv2
        exact hv'
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe,
        extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.id_comp, Function.comp_id, hchart x, hPsi,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans]
      exact (chartAt (Fin (m + 1) → ℂ) x).right_inv hv'
    have hderiv : HasMFDerivAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℂ) Psi x
        (Phi.symm : (Fin (2 * (m + 1)) → ℝ) →L[ℝ] (Fin (m + 1) → ℂ)) := by
      refine ⟨Psi.contMDiff.continuous.continuousAt, ?_⟩
      refine (Phi.symm.hasFDerivAt.hasFDerivWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [extChartAt_target_mem_nhdsWithin
          (I := 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)) x] with v hv
        exact hcomp v hv
      · have hmem : extChartAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) x x ∈
            (extChartAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) x).target :=
          (extChartAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) x).map_source (mem_extChartAt_source x)
        rw [hcomp _ hmem]
    exact hderiv.mfderiv
  -- The section.
  let soldFun : ∀ x : P, V.Fiber x := fun x => Projectivization.homogeneousSection (𝕜 := ℂ)
    (n := m + 1) 1 (MvPolynomial.X (Fin.last (m + 1))) x
  -- The vector bundle is smooth for the transported base charts.
  have hVBnew : ContMDiffVectorBundle ∞ ℂ V.Fiber 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) := by
    refine ⟨fun e e' _ _ => ?_⟩
    haveI := hVB
    have hold : ContMDiffOn 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
        (fun b : P => (e.coordChangeL ℝ e' b : ℂ →L[ℝ] ℂ)) (e.baseSet ∩ e'.baseSet) :=
      contMDiffOn_coordChangeL e e'
    have hcompOn := hold.comp Psi.contMDiff.contMDiffOn (t := e.baseSet ∩ e'.baseSet)
      (fun y hy => by rw [Set.mem_preimage, hPsi]; exact hy)
    have hfun : (fun b : P => (e.coordChangeL ℝ e' b : ℂ →L[ℝ] ℂ)) =
        (fun b : P => (e.coordChangeL ℝ e' b : ℂ →L[ℝ] ℂ)) ∘ Psi := by
      funext y
      simp [hPsi]
    rw [hfun]
    exact hcompOn
  haveI := hVBnew
  -- The section is smooth for the transported base charts.
  have hSecNew : ContMDiff 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)
      (𝓘(ℝ, Fin (2 * (m + 1)) → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun x => Bundle.TotalSpace.mk' ℂ (E := V.Fiber) x (soldFun x)) := by
    intro x₀
    rw [Bundle.contMDiffAt_section_iff]
    have hold := (Bundle.contMDiffAt_section_iff (s := soldFun) x₀).mp (hSec x₀)
    have hcompAt := hold.comp_of_eq (Psi.contMDiff x₀) (hPsi x₀)
    exact hcompAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp only [Function.comp_apply]; rw [hPsi y])
  let s : ContMDiffSection 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ℂ ∞ V.Fiber := ⟨soldFun, hSecNew⟩
  -- The orientation computation along `Phi`.
  have hPhiProof : Orientation.map (Fin (2 * (m + 1))) Phi.toLinearEquiv
      (Orientation.reindex ℝ (Fin (m + 1) → ℂ) (finCongr (by simp))
        (TauCeti.complexOrientation (Fin (m + 1) → ℂ))) =
      (Pi.basisFun ℝ (Fin (2 * (m + 1)))).orientation := by
    set B := (Complex.piBasisOneI (m + 1)).reindex
      (finCongr (by ring : (m + 1) * 2 = 2 * (m + 1))) with hBdef
    have hPhiLin : Phi.toLinearEquiv = B.equivFun := rfl
    have hmapB : Orientation.map (Fin (2 * (m + 1))) Phi.toLinearEquiv B.orientation =
        (Pi.basisFun ℝ (Fin (2 * (m + 1)))).orientation := by
      rw [← Module.Basis.orientation_map, hPhiLin]
      congr 1
      apply Module.Basis.eq_of_apply_eq
      intro i
      ext j
      simp [Module.Basis.map_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    have hbasisOri : Orientation.reindex ℝ (Fin (m + 1) → ℂ) (finCongr (by simp))
        (TauCeti.complexOrientation (Fin (m + 1) → ℂ)) = B.orientation := by
      have h := (Pi.basisFun ℂ (Fin (m + 1))).complexOrientation_eq_reindex
        (m := m + 1) (by simp [Module.finrank_pi_fintype])
      refine h.symm.trans ?_
      rw [← Module.Basis.orientation_reindex]
      congr 1
      apply Module.Basis.eq_of_apply_eq
      intro j
      obtain ⟨⟨i, k⟩, rfl⟩ := (TauCeti.complexRealIndexEquiv (m + 1)).surjective j
      have hidx : (finCongr (by ring : (m + 1) * 2 = 2 * (m + 1))).symm
          (TauCeti.complexRealIndexEquiv (m + 1) (i, k)) = finProdFinEquiv (i, k) := by
        apply Fin.ext
        simp [TauCeti.complexRealIndexEquiv_apply_val, Nat.add_comm]
      rw [hBdef]
      simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply, hidx]
      simp [Complex.piBasisOneI, Module.Basis.smulTower'_apply]
    rw [hbasisOri]
    exact hmapB
  -- The transported orientation.
  have hfPsi1 : ContMDiff 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℂ) 1 Psi :=
    Psi.contMDiff.of_le (by simp)
  have hdfPsi : ∀ x : P, (mfderiv 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℂ) Psi x).IsInvertible :=
    fun x => ⟨Phi.symm, (hmfderivPsi x).symm⟩
  have hιFin : Fintype.card (Fin (2 * (m + 1))) =
      Module.finrank ℝ (Fin (2 * (m + 1)) → ℝ) := by simp [Module.finrank_pi_fintype]
  let oOld := (TauCeti.complexManifoldOrientation (Fin (m + 1) → ℂ) P).reindex
    (finCongr (by simp : 2 * Module.finrank ℂ (Fin (m + 1) → ℂ) = 2 * (m + 1)))
  have hoOld : oOld = (TauCeti.complexManifoldOrientation (Fin (m + 1) → ℂ) P).reindex
      (finCongr (by simp : 2 * Module.finrank ℂ (Fin (m + 1) → ℂ) = 2 * (m + 1))) := rfl
  let oNew : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) P
      (Fin (2 * (m + 1))) := oOld.pullback hfPsi1 hdfPsi hιFin
  have hoNew : oNew = oOld.pullback hfPsi1 hdfPsi hιFin := rfl
  have hOrient : ∀ x : P, oNew.orientationAt x =
      (Pi.basisFun ℝ (Fin (2 * (m + 1)))).orientation := by
    intro x
    apply (Orientation.map (Fin (2 * (m + 1))) Phi.symm.toLinearEquiv).injective
    have hrhs : Orientation.map (Fin (2 * (m + 1))) Phi.symm.toLinearEquiv
        (Pi.basisFun ℝ (Fin (2 * (m + 1)))).orientation =
        Orientation.reindex ℝ (Fin (m + 1) → ℂ) (finCongr (by simp))
          (TauCeti.complexOrientation (Fin (m + 1) → ℂ)) := by
      have h := congrArg (Orientation.map (Fin (2 * (m + 1))) Phi.symm.toLinearEquiv) hPhiProof
      simpa only [ContinuousLinearEquiv.toLinearEquiv_symm, ← Orientation.map_symm,
        Equiv.symm_apply_apply] using h.symm
    rw [hrhs]
    have hmap := TauCeti.Manifold.Orientation.map_orientationAt_pullback oOld hfPsi1 hdfPsi
      hιFin x Phi.symm (hmfderivPsi x).symm
    have hmain : (Orientation.map (Fin (2 * (m + 1))) Phi.symm.toLinearEquiv)
        (oNew.orientationAt x) = oOld.orientationAt x :=
      hmap.trans (by rw [hPsi x])
    exact hmain.trans (by
      rw [hoOld, TauCeti.Manifold.Orientation.orientationAt_reindex,
        TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation]
      rfl)
  -- Regularity transports along `Psi`, with derivative `Phi.symm`.
  have hRegNew : TauCeti.IsRegularSectionParameter (X := Fin (2 * (m + 1)) → ℝ) (Λ := Unit)
      (M := P) (B := P) (F := ℂ) (E := V.Fiber)
      (fun z : P × Unit => z.1) (fun z => s z.1) () := by
    rw [TauCeti.isRegularSectionParameter_iff]
    intro x hx
    have hx0 : soldFun x = 0 := hx
    have holdSurj := (TauCeti.isRegularSectionParameter_iff.mp hReg) x hx0
    have hsOld : MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ)
        (fun z => (trivializationAt ℂ V.Fiber (id (Psi x)) ⟨id z, soldFun z⟩).2) (Psi x) := by
      rw [hPsi x]
      exact ((Bundle.contMDiffAt_section_iff x).mp (hSec x)).mdifferentiableAt (by simp)
    have hcompEq := TauCeti.sectionLinearization_comp (𝕜 := ℝ)
      (IM := 𝓘(ℝ, Fin (m + 1) → ℂ)) (IN := 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ))
      (b := (id : P → P)) (s := fun y : P => soldFun y) (g := (Psi : P → P)) (y := x)
      ((Psi.contMDiff x).mdifferentiableAt (by simp)) hsOld
    rw [hmfderivPsi x] at hcompEq
    have hgoalEq : TauCeti.sectionLinearization (F := ℂ)
        𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) id (fun z : P => soldFun z) x =
      TauCeti.sectionLinearization (F := ℂ) 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) (id ∘ Psi)
        (fun z => soldFun (Psi z)) x := by
      rw [TauCeti.sectionLinearization_def, TauCeti.sectionLinearization_def]
      congr 1
      · ext v
        simp only [id_eq, Function.comp_apply, Bundle.Trivialization.symmL_apply,
          mem_baseSet_trivializationAt, hPsi x]
        have hbPsi : Psi x ∈ (trivializationAt ℂ V.Fiber x).baseSet := by
          rw [hPsi x]
          exact mem_baseSet_trivializationAt ℂ V.Fiber x
        have h1 : (trivializationAt ℂ V.Fiber x).symmL ℝ (Psi x) v =
            (trivializationAt ℂ V.Fiber x).symm (Psi x) v :=
          Bundle.Trivialization.symmL_apply _ hbPsi v
        exact (congrArg (fun w : P => (trivializationAt ℂ V.Fiber x).symm w v)
          (hPsi x).symm).trans h1.symm
      · congr 1
        funext y
        simp only [id_eq, Function.comp_apply, hPsi x]
        rw [hPsi y]
    show Function.Surjective (TauCeti.sectionLinearization (F := ℂ)
      𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) id (fun z : P => soldFun z) x)
    rw [hgoalEq, hcompEq, hPsi x]
    exact holdSurj.comp Phi.symm.surjective
  refine ⟨hManNew, hVBnew, oNew, hOrient, hPhiProof, s, hRegNew, fun x => rfl⟩

end HodgeAtoms
