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
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class.api
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.LinearAlgebra.Complex.Orientation
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.Orientation.Preserving
import SymplecticGeometry.Geometry.Manifold.Orientation.Reindex
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

public section

open AlgebraicTopology Bundle CategoryTheory MonoidalCategory TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)
local notation "Euc" n => EuclideanSpace ℂ (Fin n)

/-- The ambient first conjunct of `projectiveHyperplaneZeroLocusData`: for the real
manifold structure on `CP (m + 1)` transported along `Phi` from the complex charts,
any smooth orientation positive in those charts and compatible with `Phi` induces the
complex projective fundamental class. -/
@[blueprint "real_realization_ambient_fundamental"]
theorem projectiveHyperplaneAmbientFundamental (m : ℕ) :
    let Phi : (Fin (m + 1) → ℂ) ≃L[ℝ] (Fin (2 * (m + 1)) → ℝ) :=
      ((Complex.piBasisOneI (m + 1)).reindex (finCongr (by ring))).equivFunL
    let e := Phi.toHomeomorph.chartedSpaceComp (CP (m + 1))
    letI : ChartedSpace (Fin (2 * (m + 1)) → ℝ) (CP (m + 1)) := e
    ∀ (_ : IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ∞ (CP (m + 1)))
      (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) (CP (m + 1))
        (Fin (2 * (m + 1))))
      (hComplexOrientation : ∀ x,
        oSmoothM.orientationAt x = (Pi.basisFun ℝ (Fin (2 * (m + 1)))).orientation)
      (hPhi : Orientation.map (Fin (2 * (m + 1))) Phi.toLinearEquiv
        (Orientation.reindex ℝ _ (finCongr (by simp))
          (TauCeti.complexOrientation (Fin (m + 1) → ℂ))) =
        (Pi.basisFun ℝ (Fin (2 * (m + 1)))).orientation),
      let oM := Eq.mp
        (congrArg (TauCeti.HomologicalOrientation (CP (m + 1)) (Fin (2 * (m + 1)) → ℝ))
          (by omega : (2 * (m + 1) - 1) + 1 = 2 * (m + 1)))
        ((oSmoothM.reindex (finCongr (by omega :
          2 * (m + 1) = (2 * (m + 1) - 1) + 1))).toHomologicalOrientation
          ((Module.finrank_fin_fun ℝ).trans (by omega :
            2 * (m + 1) = (2 * (m + 1) - 1) + 1)))
      oM.fundamentalClass (Module.finrank_fin_fun ℝ) =
        projectiveComplexFundamentalClass (m + 1) := by
  intro Phi e hManB oSmoothM hComplexOrientation hPhi
  haveI hManB1 := hManB.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  -- The Euclidean complex model, with its complex and scalar-restricted real structures.
  set Φe := (EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm.toDiffeomorph with hΦe
  letI : ChartedSpace (Euc (m + 1)) (CP (m + 1)) :=
    Φe.toHomeomorph.chartedSpaceComp (CP (m + 1))
  haveI hComplexA :=
    (Φe.isManifold_chartedSpaceComp (CP (m + 1))).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  letI : InnerProductSpace ℝ (Euc (m + 1)) := InnerProductSpace.complexToReal
  haveI hManA := hComplexA.restrictScalars ℝ
  haveI hManN :=
    ((inferInstance : IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ∞ (CP (m + 1))).restrictScalars ℝ).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  -- The complex orientations of the native and Euclidean models, at index `Fin (2 * (m + 1))`.
  set oN0 : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (m + 1) → ℂ) (CP (m + 1))
      (Fin (2 * (m + 1))) :=
    (TauCeti.complexManifoldOrientation (Fin (m + 1) → ℂ) (CP (m + 1))).reindex
      (finCongr (by simp : 2 * Module.finrank ℂ (Fin (m + 1) → ℂ) = 2 * (m + 1))) with hoN0def
  set oA0 : TauCeti.Manifold.Orientation 𝓘(ℝ, Euc (m + 1)) (CP (m + 1))
      (Fin (2 * (m + 1))) :=
    (TauCeti.complexManifoldOrientation (Euc (m + 1)) (CP (m + 1))).reindex
      (finCongr (by simp :
        2 * Module.finrank ℂ (Euc (m + 1)) = 2 * (m + 1))) with hoA0def
  have hoN0 : ∀ x : CP (m + 1), oN0.orientationAt x =
      Orientation.reindex ℝ (Fin (m + 1) → ℂ)
        (finCongr (by simp : 2 * Module.finrank ℂ (Fin (m + 1) → ℂ) = 2 * (m + 1)))
        (TauCeti.complexOrientation (Fin (m + 1) → ℂ)) := by
    intro x
    rw [hoN0def, TauCeti.Manifold.Orientation.orientationAt_reindex,
      TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation]
    rfl
  have hoA0 : ∀ x : CP (m + 1), oA0.orientationAt x =
      Orientation.reindex ℝ (Euc (m + 1))
        (finCongr (by simp :
          2 * Module.finrank ℂ (Euc (m + 1)) = 2 * (m + 1)))
        (TauCeti.complexOrientation (Euc (m + 1))) := by
    intro x
    rw [hoA0def, TauCeti.Manifold.Orientation.orientationAt_reindex,
      TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation]
    rfl
  -- The identity diffeomorphisms between the three charted spaces.
  let PhiD : (Fin (m + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)⟯
      (Fin (2 * (m + 1)) → ℝ) := Phi.toDiffeomorph
  set δB := PhiD.chartedSpaceCompDiffeomorph (CP (m + 1)) with hδBdef
  set δA := Φe.chartedSpaceCompDiffeomorph (CP (m + 1)) with hδAdef
  set δAreal := δA.symm.restrictScalars' ℝ with hδArealdef
  set Ψ := δB.trans δAreal with hΨdef
  have hδB : ∀ x : CP (m + 1), δB x = x :=
    fun x => congrFun (Diffeomorph.coe_chartedSpaceCompDiffeomorph PhiD (CP (m + 1))) x
  have hδAreal : ∀ x : CP (m + 1), δAreal x = x := by
    intro x
    simp only [hδArealdef, hδAdef, Diffeomorph.coe_restrictScalars',
      Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm, id_eq]
  have hΨ : ∀ x : CP (m + 1), Ψ x = x := by
    intro x
    rw [hΨdef]
    show δAreal (δB x) = x
    rw [hδB x, hδAreal x]
  -- The derivative of `δB` is `Phi.symm`.
  have hchartB : ∀ x : CP (m + 1), chartAt (Fin (2 * (m + 1)) → ℝ) x =
      chartAt (Fin (m + 1) → ℂ) x ≫ₕ Phi.toHomeomorph.toOpenPartialHomeomorph :=
    fun x => Homeomorph.chartAt_chartedSpaceComp Phi.toHomeomorph x
  have hmfderivδB : ∀ x : CP (m + 1),
      mfderiv 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℂ) δB x =
        (Phi.symm : (Fin (2 * (m + 1)) → ℝ) →L[ℝ] (Fin (m + 1) → ℂ)) := by
    intro x
    have hcomp : ∀ v ∈ (extChartAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) x).target,
        writtenInExtChartAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℂ) x δB v =
          Phi.symm v := by
      intro v hv
      have hv' : Phi.symm v ∈ (chartAt (Fin (m + 1) → ℂ) x).target := by
        have hv2 : v ∈ (chartAt (Fin (2 * (m + 1)) → ℝ) x).target := by
          simpa only [extChartAt_target, ModelWithCorners.range_eq_univ, Set.univ_inter,
            Set.inter_univ, modelWithCornersSelf_coe_symm, Set.preimage_id] using hv
        rw [hchartB x, OpenPartialHomeomorph.trans_target] at hv2
        obtain ⟨-, hv'⟩ := hv2
        exact hv'
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe,
        extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.id_comp, Function.comp_id, hchartB x, hδB,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans]
      exact (chartAt (Fin (m + 1) → ℂ) x).right_inv hv'
    have hderiv : HasMFDerivAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℂ) δB x
        (Phi.symm : (Fin (2 * (m + 1)) → ℝ) →L[ℝ] (Fin (m + 1) → ℂ)) := by
      refine ⟨δB.contMDiff.continuous.continuousAt, ?_⟩
      refine (Phi.symm.hasFDerivAt.hasFDerivWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [extChartAt_target_mem_nhdsWithin
          (I := 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)) x] with v hv
        exact hcomp v hv
      · have hmem : extChartAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) x x ∈
            (extChartAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) x).target :=
          (extChartAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) x).map_source (mem_extChartAt_source x)
        rw [hcomp _ hmem]
    exact hderiv.mfderiv
  -- The derivative of `δAreal` is the Euclidean equivalence, read over `ℝ`.
  set eA : (Fin (m + 1) → ℂ) ≃L[ℝ] Euc (m + 1) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm.restrictScalars' ℝ with heA
  have hchartA : ∀ x : CP (m + 1), chartAt (Euc (m + 1)) x =
      chartAt (Fin (m + 1) → ℂ) x ≫ₕ Φe.toHomeomorph.toOpenPartialHomeomorph :=
    fun x => Homeomorph.chartAt_chartedSpaceComp Φe.toHomeomorph x
  have hmfderivδAreal : ∀ x : CP (m + 1),
      mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Euc (m + 1)) δAreal x =
        eA.toContinuousLinearMap := by
    intro x
    have hcomp : ∀ v ∈ (extChartAt 𝓘(ℝ, Fin (m + 1) → ℂ) x).target,
        writtenInExtChartAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Euc (m + 1)) x δAreal v =
          eA v := by
      intro v hv
      have hv2 : v ∈ (chartAt (Fin (m + 1) → ℂ) x).target := by
        simpa only [extChartAt_target, ModelWithCorners.range_eq_univ, Set.univ_inter,
          Set.inter_univ, modelWithCornersSelf_coe_symm, Set.preimage_id] using hv
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe,
        extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.id_comp, Function.comp_id, hchartA x, hδAreal,
        OpenPartialHomeomorph.coe_trans,
        heA, ContinuousLinearEquiv.coe_restrictScalars']
      exact congrArg Φe ((chartAt (Fin (m + 1) → ℂ) x).right_inv hv2)
    have hderiv : HasMFDerivAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Euc (m + 1)) δAreal x
        eA.toContinuousLinearMap := by
      refine ⟨δAreal.contMDiff.continuous.continuousAt, ?_⟩
      refine (eA.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [extChartAt_target_mem_nhdsWithin
          (I := 𝓘(ℝ, Fin (m + 1) → ℂ)) x] with v hv
        exact hcomp v hv
      · have hmem : extChartAt 𝓘(ℝ, Fin (m + 1) → ℂ) x x ∈
            (extChartAt 𝓘(ℝ, Fin (m + 1) → ℂ) x).target :=
          (extChartAt 𝓘(ℝ, Fin (m + 1) → ℂ) x).map_source (mem_extChartAt_source x)
        exact hcomp _ hmem
    exact hderiv.mfderiv
  -- `δB` preserves orientations: by `hPhi`, `Phi.symm` sends the standard orientation
  -- to the reindexed complex orientation.
  have hpresB0 : ∀ x : CP (m + 1),
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt oSmoothM oN0 δB x := by
    intro x
    rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq oSmoothM oN0 δB x
      Phi.symm (hmfderivδB x).symm, hComplexOrientation x, hδB x, hoN0 x]
    show (Orientation.map (Fin (2 * (m + 1))) Phi.symm.toLinearEquiv)
        (Pi.basisFun ℝ (Fin (2 * (m + 1)))).orientation =
      Orientation.reindex ℝ (Fin (m + 1) → ℂ)
        (finCongr (by simp : 2 * Module.finrank ℂ (Fin (m + 1) → ℂ) = 2 * (m + 1)))
        (TauCeti.complexOrientation (Fin (m + 1) → ℂ))
    have h := congrArg (Orientation.map (Fin (2 * (m + 1))) Phi.symm.toLinearEquiv) hPhi
    simpa only [ContinuousLinearEquiv.toLinearEquiv_symm, ← Orientation.map_symm,
      Equiv.symm_apply_apply] using h.symm
  -- `δAreal` preserves orientations: the Euclidean equivalence is complex linear.
  have hpresA0 : ∀ x : CP (m + 1),
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt oN0 oA0 δAreal x := by
    intro x
    rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq oN0 oA0 δAreal x
      eA (hmfderivδAreal x).symm,
      hδAreal x, hoN0 x, hoA0 x, heA]
    simp only [ContinuousLinearEquiv.restrictScalars'_toLinearEquiv]
    have hmap := LinearEquiv.map_complexOrientation
      (EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm.toLinearEquiv
    have hstep : (Orientation.map (Fin (2 * (m + 1)))
        ((EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm.toLinearEquiv.restrictScalars ℝ)
        (Orientation.reindex ℝ (Fin (m + 1) → ℂ)
          (finCongr (by simp : 2 * Module.finrank ℂ (Fin (m + 1) → ℂ) = 2 * (m + 1)))
          (TauCeti.complexOrientation (Fin (m + 1) → ℂ)))) =
      Orientation.reindex ℝ (Euc (m + 1))
        (finCongr (by simp : 2 * Module.finrank ℂ (Euc (m + 1)) = 2 * (m + 1)))
        (TauCeti.complexOrientation (Euc (m + 1))) := by
      rw [Orientation.map_reindex, hmap, ← Orientation.reindex_trans]
      congr 1
    exact hstep
  -- Reindex to degree `(2 * m + 1) + 1` and compose.
  set σ1 : Fin (2 * (m + 1)) ≃ Fin ((2 * m + 1) + 1) :=
    finCongr (by omega) with hσ1
  set oA' : TauCeti.Manifold.Orientation 𝓘(ℝ, Euc (m + 1)) (CP (m + 1))
      (Fin ((2 * m + 1) + 1)) :=
    (TauCeti.complexManifoldOrientation (Euc (m + 1)) (CP (m + 1))).reindex
      (finCongr (by rw [finrank_euclideanSpace_fin]; omega :
        2 * Module.finrank ℂ (Euc (m + 1)) = (2 * m + 1) + 1)) with hoA'def
  have hoA' : oA0.reindex σ1 = oA' :=
    TauCeti.Manifold.Orientation.reindex_finCongr_reindex_finCongr _ _ _
  have hpresΨ : ∀ x : CP (m + 1),
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (oSmoothM.reindex σ1) oA' Ψ x := by
    intro x
    have hB := (hpresB0 x).reindex σ1
    have hA := (hpresA0 (δB x)).reindex σ1
    rw [hoA'] at hA
    have hcomp := hA.comp hB
    rw [hΨdef]
    exact hcomp
  -- Transport of fundamental classes along `Ψ`, which is the identity.
  have hE : Module.finrank ℝ (Fin (2 * (m + 1)) → ℝ) = (2 * m + 1) + 1 :=
    (Module.finrank_fin_fun ℝ).trans (by omega)
  have hF : Module.finrank ℝ (Euc (m + 1)) = (2 * m + 1) + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; omega
  have hmapFund := Diffeomorph.mapFundamentalClass_toHomologicalOrientation
    (o := oSmoothM.reindex σ1) (o' := oA') hE hF Ψ (by simp) hpresΨ
  have hΨmap : Ψ.toHomeomorph.toContinuousMap = ContinuousMap.id (CP (m + 1)) :=
    ContinuousMap.ext fun x => hΨ x
  have hid : ((oSmoothM.reindex σ1).toHomologicalOrientation hE).mapFundamentalClass hE
        (ContinuousMap.id (CP (m + 1))) =
      ((oSmoothM.reindex σ1).toHomologicalOrientation hE).fundamentalClass hE :=
    TauCeti.HomologicalOrientation.mapFundamentalClass_id
      ((oSmoothM.reindex σ1).toHomologicalOrientation hE) hE
  have hchain : ((oSmoothM.reindex σ1).toHomologicalOrientation hE).fundamentalClass hE =
      projectiveComplexFundamentalClass (m + 1) := by
    rw [← hid, ← hΨmap]
    exact hmapFund.trans (projectiveComplexFundamentalClass_succ m).symm
  refine Eq.trans ?_ hchain
  rfl

end HodgeAtoms
