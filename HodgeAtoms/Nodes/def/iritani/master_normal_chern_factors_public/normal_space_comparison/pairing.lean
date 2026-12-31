module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import HodgeConjecture.Definitions.Topology.Dimension.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import Mathlib.CategoryTheory.Monoidal.Ring
import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.HolomorphicCharts
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff Topology

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- The fibre pairing for the normal space: at a complex point `z` of the centre `Z`,
there is a continuous complex-linear map from the ambient tangent space at `z` to
`Fin r → ℂ` whose kernel is exactly the tangent range of the centre (in particular it
kills `T_z Z`). -/
theorem exists_normalPairingMap_ker_eq_tangentRange
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (z : ComplexPoint Z[X,I]) :
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
      SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
    let i : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
    have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
    let emb : TauCeti.SmoothEmbedding
        𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
        𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω
        (ComplexPoint Z[X,I]) (ComplexPoint X) :=
      TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
        (closedImmersion_complexPoint_isSmoothEmbedding i
          (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme))
    ∃ g : TangentSpace 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) (emb z) →L[ℂ]
        (Fin r → ℂ),
      ∀ v, g v = 0 ↔ v ∈ emb.isImmersion.tangentRange z WithTop.top_ne_zero := by
  intro i hCI emb
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
  haveI : IsClosedImmersion i.left := hCI
  set m := TopologicalSpace.dim I.subscheme with hm
  set d := TopologicalSpace.dim X.left with hd
  have hmr : m + r = d := by
    have hJac : JacobsonSpace I.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.hom)
    have hcl : closure (closedPoints I.subscheme) = Set.univ := by
      simpa using JacobsonSpace.closure_inter_closedPoints (X := I.subscheme) isClosed_univ
    obtain ⟨w, hw⟩ : (closedPoints I.subscheme).Nonempty := by
      rw [← closure_nonempty_iff, hcl]
      exact Set.univ_nonempty
    have hwX : IsClosed ({I.subschemeι w} : Set X.left) := by
      simpa [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap _ hw
    obtain ⟨k, hkZ, hkX⟩ := hcodim w
    have hZ : Order.coheight w = m :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := I.subschemeι ≫ X.hom) w hw
    have hX : Order.coheight (I.subschemeι w) = d :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := X.hom) (I.subschemeι w) hwX
    have hkZ' : k = m := Nat.cast_injective (hkZ.trans hZ)
    have hkX' : k + r = d := Nat.cast_injective (hkX.trans hX)
    omega
  have hdim : r = d - m := by omega
  set e := ComplexPoint.closedImmersionHolomorphicFlatteningChart X Z[X,I] i m d z with he
  set cc := ComplexPoint.closedImmersionNormalCoordinateChange X Z[X,I] i m d z with hcc_def
  set lc := ComplexPoint.localChart X d (Point.map i z) with hlc
  have hembz : emb z = Point.map i z :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ z
  have hzX : emb z ∈ e.source := by
    rw [hembz]
    exact ComplexPoint.closedImmersionHolomorphicFlatteningChart_mem_source X Z[X,I] i m d z
  have hmem : emb z ∈ lc.source := by
    rw [hembz]
    exact ComplexPoint.mem_localChart_source X d _
  have hemb : MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin d → ℂ) (⇑emb) z :=
    (emb.isImmersion.contMDiff z).mdifferentiableAt (by simp)
  have hloc : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (lc.extend 𝓘(ℂ, Fin d → ℂ)) (emb z) :=
    OpenPartialHomeomorph.mdifferentiableAt_extend
      (IsManifold.chart_mem_maximalAtlas (Point.map i z)) hmem
  have hcc : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) cc
      (lc (Point.map i z)) := by
    have ha := (ComplexPoint.analyticAt_closedImmersionNormalCoordinateChange
      X Z[X,I] i m d z).differentiableAt
    rw [mdifferentiableAt_iff]
    exact ⟨ha.continuousAt, by
      simpa [writtenInExtChartAt] using ha.differentiableWithinAt⟩
  have hev : (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))) =ᶠ[𝓝 (emb z)]
      cc ∘ (lc.extend 𝓘(ℂ, Fin d → ℂ)) := by
    filter_upwards [e.open_source.mem_nhds hzX, lc.open_source.mem_nhds hmem] with y hy1 hy2
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      id_eq]
    simp [he, hcc_def, hlc,
      ComplexPoint.closedImmersionHolomorphicFlatteningChart_apply,
      ComplexPoint.closedImmersionStandardFlatteningChart_apply,
      ComplexPoint.closedImmersionFlatteningChart_apply,
      ComplexPoint.closedImmersionNormalCoordinateChange,
      ComplexPoint.closedImmersionNormalCoordinatesLinearEquiv]
  have hchart : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ)
      𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))) (emb z) :=
    MDifferentiableAt.congr_of_eventuallyEq
      (MDifferentiableAt.comp_of_eq (emb z) hcc hloc (by
        rw [hembz]
        simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
          modelWithCornersSelf_coe, id_eq])) hev
  have hcenter : e (emb z) = (ComplexPoint.localChart Z[X,I] m z z, 0) := by
    rw [hembz]
    exact ComplexPoint.closedImmersionHolomorphicFlatteningChart_center X Z[X,I] i m d z
  have hccsymm_pt : cc.symm (ComplexPoint.localChart Z[X,I] m z z, 0) =
      lc (Point.map i z) := by
    rw [← ComplexPoint.closedImmersionNormalCoordinateChange_center X Z[X,I] i m d z]
    exact cc.left_inv (ComplexPoint.closedImmersionNormalCoordinateChange_mem_source
      X Z[X,I] i m d z)
  have hccsymm : MDifferentiableAt 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))
      𝓘(ℂ, Fin d → ℂ) cc.symm (ComplexPoint.localChart Z[X,I] m z z, 0) := by
    have ha := (ComplexPoint.analyticAt_closedImmersionNormalCoordinateChange_symm
      X Z[X,I] i m d z).differentiableAt
    rw [mdifferentiableAt_iff]
    exact ⟨ha.continuousAt, by
      simpa [writtenInExtChartAt] using ha.differentiableWithinAt⟩
  have hlocsymm : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
      ((lc.extend 𝓘(ℂ, Fin d → ℂ)).symm) (cc.symm (ComplexPoint.localChart Z[X,I] m z z, 0)) := by
    apply OpenPartialHomeomorph.mdifferentiableAt_extend_symm_of_mem_interior (n := ω)
      (by simp) (IsManifold.chart_mem_maximalAtlas (Point.map i z))
    rw [hccsymm_pt, OpenPartialHomeomorph.extend_target']
    simp only [modelWithCornersSelf_coe, Set.image_id]
    have hmem' : Point.map i z ∈ lc.source := hembz ▸ hmem
    exact mem_interior_iff_mem_nhds.mpr
      (lc.open_target.mem_nhds (lc.map_source hmem'))
  have hsymm_apply : ∀ v, ((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))).symm) v =
      e.symm v := by
    intro v
    simp [OpenPartialHomeomorph.extend]
  have hsymm_ev : (((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)))).symm) =ᶠ[𝓝
      (ComplexPoint.localChart Z[X,I] m z z, 0)]
      ((lc.extend 𝓘(ℂ, Fin d → ℂ)).symm) ∘ cc.symm := by
    filter_upwards with v
    have h2 : ∀ w, ((lc.extend 𝓘(ℂ, Fin d → ℂ)).symm) w = lc.symm w := by
      intro w
      simp [OpenPartialHomeomorph.extend]
    simp only [Function.comp_apply, hsymm_apply, h2]
    rw [he]
    exact ComplexPoint.closedImmersionHolomorphicFlatteningChart_symm_apply
      X Z[X,I] i m d z v
  have hsymm : MDifferentiableAt 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))
      𝓘(ℂ, Fin d → ℂ) (((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)))).symm)
      (ComplexPoint.localChart Z[X,I] m z z, 0) :=
    MDifferentiableAt.congr_of_eventuallyEq
      (MDifferentiableAt.comp_of_eq (ComplexPoint.localChart Z[X,I] m z z, 0) hlocsymm hccsymm
        rfl) hsymm_ev
  set D := mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))
    (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))) (emb z) with hDdef
  set Ds := mfderiv 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) 𝓘(ℂ, Fin d → ℂ)
    (((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)))).symm)
    (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (emb z)) with hDsdef
  have hsymm_at : MDifferentiableAt 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))
      𝓘(ℂ, Fin d → ℂ) (((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)))).symm)
      (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (emb z)) := by
    have hpt : e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (emb z) =
        (ComplexPoint.localChart Z[X,I] m z z, 0) := by
      simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, id_eq]
      exact hcenter
    rwa [hpt]
  have hcomp1 : Ds.comp D = ContinuousLinearMap.id ℂ _ := by
    ext v
    simp only [hDdef, hDsdef, ContinuousLinearMap.comp_apply]
    rw [← mfderiv_comp_apply (emb z) hsymm_at hchart v]
    have hev1 : (((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)))).symm) ∘
        (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))) =ᶠ[𝓝 (emb z)] id := by
      filter_upwards [e.open_source.mem_nhds hzX] with y hy
      simp only [Function.comp_apply, hsymm_apply, OpenPartialHomeomorph.extend_coe,
        modelWithCornersSelf_coe, id_eq, id]
      exact e.left_inv hy
    rw [Filter.EventuallyEq.mfderiv_apply_eq hev1, mfderiv_id]
    exact (ContinuousLinearMap.id_apply v).symm
  have hcomp2 : D.comp Ds = ContinuousLinearMap.id ℂ _ := by
    have hchart_at : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ)
        𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)))
        (((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))).symm)
          (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (emb z))) := by
      have hpt2 : ((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))).symm)
          (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (emb z)) = emb z := by
        simp only [hsymm_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
          id_eq]
        exact e.left_inv hzX
      rwa [hpt2]
    have hDeq : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))
        (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)))
        (((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))).symm)
          (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (emb z))) = D := by
      rw [show ((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))).symm)
          (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (emb z)) = emb z from by
        simp only [hsymm_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
          id_eq]
        exact e.left_inv hzX]
    have hev2 : (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))) ∘
        (((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)))).symm) =ᶠ[𝓝
        (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (emb z))] id := by
      have htgt : e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (emb z) ∈
          (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))).target := by
        rw [OpenPartialHomeomorph.extend_target']
        exact ⟨e (emb z), e.map_source hzX, by
          simp [OpenPartialHomeomorph.extend_coe]⟩
      filter_upwards [(OpenPartialHomeomorph.isOpen_extend_target e).mem_nhds htgt] with w hw
      have hw' : w ∈ e.target := by
        simpa [OpenPartialHomeomorph.extend_target', modelWithCornersSelf_coe] using hw
      simp only [Function.comp_apply, hsymm_apply, OpenPartialHomeomorph.extend_coe,
        modelWithCornersSelf_coe, id_eq, id]
      exact e.right_inv hw'
    ext v
    show D (Ds v) = v
    have step1 : D (Ds v) =
        mfderiv 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))
          ((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))) ∘
            (((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)))).symm))
          (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (emb z)) v := by
      rw [← hDeq, hDsdef]
      exact (mfderiv_comp_apply (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) (emb z))
        hchart_at hsymm_at v).symm
    rw [step1, Filter.EventuallyEq.mfderiv_apply_eq hev2 v]
    simp only [mfderiv_id, ContinuousLinearMap.id_apply]
  set eD := ContinuousLinearEquiv.ofContinuousLinearMap D Ds hcomp2 hcomp1 with heDdef
  set g2 : TangentSpace 𝓘(ℂ, Fin d → ℂ) (emb z) →L[ℂ] (Fin (d - m) → ℂ) :=
    (ContinuousLinearMap.snd ℂ (Fin m → ℂ) (Fin (d - m) → ℂ)).comp D with hg2def
  have hker : LinearMap.ker g2.toLinearMap =
      emb.isImmersion.tangentRange z WithTop.top_ne_zero := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      rw [Manifold.IsImmersion.mem_tangentRange_iff] at hv
      obtain ⟨u, hu⟩ := hv
      have hev0 : (Prod.snd ∘ (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))) ∘ (⇑emb)) =ᶠ[𝓝 z]
          (fun _ => (0 : Fin (d - m) → ℂ)) := by
        have hcont : ∀ᶠ y in 𝓝 z, emb y ∈ e.source :=
          hemb.continuousAt.eventually
            (e.open_source.mem_nhds hzX)
        filter_upwards [hcont] with y hy
        simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
          modelWithCornersSelf_coe, id_eq]
        exact (ComplexPoint.closedImmersionHolomorphicFlatteningChart_mem_range_iff
          X Z[X,I] i m d z (emb y) hy).mp
          ⟨y, (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ y).symm⟩
      show g2 v = 0
      have hsnd : ∀ x : (Fin m → ℂ) × (Fin (d - m) → ℂ),
          MDifferentiableAt 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) 𝓘(ℂ, Fin (d - m) → ℂ)
            Prod.snd x := by
        intro x
        exact ((contDiff_snd (n := 1)).contMDiff x).mdifferentiableAt one_ne_zero
      have step : mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (d - m) → ℂ)
            (Prod.snd ∘ (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))) ∘ (⇑emb)) z u =
          Prod.snd (D (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin d → ℂ) (⇑emb) z u)) := by
        have hsndiff : mfderiv 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ)) 𝓘(ℂ, Fin (d - m) → ℂ)
            Prod.snd (((e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))) ∘ (⇑emb)) z) =
            ContinuousLinearMap.snd ℂ (Fin m → ℂ) (Fin (d - m) → ℂ) := by
          ext w
          simp only [mfderiv_eq_fderiv, fderiv_snd, ContinuousLinearMap.comp_apply]
          rfl
        rw [mfderiv_comp_apply z (hsnd _) (MDifferentiableAt.comp_of_eq z hchart hemb rfl) u,
          hsndiff, mfderiv_comp_apply z hchart hemb u]
        rfl
      have step1eq : g2 v = mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (d - m) → ℂ)
            (Prod.snd ∘ (e.extend 𝓘(ℂ, (Fin m → ℂ) × (Fin (d - m) → ℂ))) ∘ (⇑emb)) z u := by
        simp only [hg2def, ContinuousLinearMap.comp_apply, ← hu]
        exact step.symm
      rw [step1eq, Filter.EventuallyEq.mfderiv_apply_eq hev0, mfderiv_const]
      rfl
    · have h1 : Module.finrank ℂ (emb.isImmersion.tangentRange z WithTop.top_ne_zero) = m := by
        rw [← (emb.isImmersion.tangentSpaceEquivTangentRange z
          WithTop.top_ne_zero).finrank_eq]
        show Module.finrank ℂ (Fin m → ℂ) = m
        simp [Module.finrank_fin_fun]
      have h2 : Module.finrank ℂ (LinearMap.ker g2.toLinearMap) = m := by
        have hsurj : Function.Surjective g2 := by
          intro b
          obtain ⟨a, ha⟩ := eD.surjective (0, b)
          refine ⟨a, ?_⟩
          simp only [hg2def, ContinuousLinearMap.comp_apply]
          exact congrArg Prod.snd ha
        have hrange : LinearMap.range g2.toLinearMap = ⊤ :=
          LinearMap.range_eq_top_of_surjective _ hsurj
        have hrn := LinearMap.finrank_range_add_finrank_ker g2.toLinearMap
        rw [hrange] at hrn
        have hfin1 : Module.finrank ℂ (⊤ : Submodule ℂ (Fin (d - m) → ℂ)) = d - m := by
          simp [finrank_top, Module.finrank_fin_fun]
        have hfin2 : Module.finrank ℂ (TangentSpace 𝓘(ℂ, Fin d → ℂ) (emb z)) = d := by
          show Module.finrank ℂ (Fin d → ℂ) = d
          simp [Module.finrank_fin_fun]
        rw [hfin1, hfin2] at hrn
        omega
      rw [h1, h2]
  refine ⟨(ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin r ↦ ℂ)
      (finCongr hdim.symm)).toContinuousLinearMap.comp g2, fun v => ?_⟩
  have hzero : ((ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin r ↦ ℂ)
        (finCongr hdim.symm)) (g2 v) = 0) ↔ g2 v = 0 := by
    constructor
    · intro h
      exact (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin r ↦ ℂ)
        (finCongr hdim.symm)).injective (h.trans (map_zero _).symm)
    · intro h
      rw [h, map_zero]
  show (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin r ↦ ℂ) (finCongr hdim.symm))
      (g2 v) = 0 ↔ v ∈ emb.isImmersion.tangentRange z WithTop.top_ne_zero
  rw [hzero]
  exact (LinearMap.mem_ker (f := g2.toLinearMap)).symm.trans (by rw [hker])

end HodgeAtoms
