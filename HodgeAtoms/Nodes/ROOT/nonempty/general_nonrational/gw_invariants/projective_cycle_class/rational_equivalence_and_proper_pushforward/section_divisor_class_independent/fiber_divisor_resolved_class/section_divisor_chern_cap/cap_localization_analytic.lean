module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.LocalHomology
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeConjecture.Definitions.AlgebraicGeometry.ClosedImmersion.HolomorphicCharts
import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.HolomorphicCharts
import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.NormalCoordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.point_map_open_embedding

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Topology
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A continuous local inverse of an open immersion of smooth complex schemes is holomorphic. -/
private theorem capLoc_contMDiffAt_inverse (U X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [SmoothOfRelativeDimension d U.hom] [SmoothOfRelativeDimension d X.hom] (j : U ⟶ X)
    [IsOpenImmersion j.left] (s : ComplexPoint X → ComplexPoint U) (u : ComplexPoint U)
    (hs : ContinuousAt s (Point.map j u)) (hsu : s (Point.map j u) = u)
    (hjs : ∀ᶠ x in 𝓝 (Point.map j u), Point.map j (s x) = x) :
    ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω s (Point.map j u) := by
  let cX := localChart X d (Point.map j u)
  let cU := localChart U d u
  let D := localEtaleCoordinates U d u
  have hx : Point.map j u ∈ cX.source := mem_localChart_source X d _
  have hu : u ∈ cU.source := mem_localChart_source U d u
  have htend : ContinuousAt cX.symm (cX (Point.map j u)) := cX.continuousAt_symm (cX.map_source hx)
  have hleft : cX.symm (cX (Point.map j u)) = Point.map j u := cX.left_inv hx
  have hcomp : ∀ᶠ w in 𝓝 (cX (Point.map j u)),
      s (cX.symm w) ∈ cU.source ∧ Point.map j (s (cX.symm w)) = cX.symm w := by
    have h1 : ∀ᶠ x in 𝓝 (Point.map j u), s x ∈ cU.source :=
      hs.preimage_mem_nhds (by rw [hsu]; exact cU.open_source.mem_nhds hu)
    have htend' : Filter.Tendsto cX.symm (𝓝 (cX (Point.map j u))) (𝓝 (Point.map j u)) := by
      have h := htend.tendsto
      rwa [hleft] at h
    exact htend'.eventually (h1.and hjs)
  have han : AnalyticAt ℂ (fun w => cU (s (cX.symm w))) (cX (Point.map j u)) := by
    refine analyticAt_pi_iff.2 fun i => ?_
    let V : U.left.Opens := D.ambientCoordinateOpen
    let t := D.ambientCoordinateSection i
    have huV : u ∈ Point.overOpen V := by
      have h : u ∈ Point.overOpen D.neighborhood := mem_localEtaleCoordinates U d u
      change u.underlying ∈ D.neighborhood.ι ''ᵁ ⊤
      rw [Scheme.Opens.ι_image_top]
      exact h
    have hmem : cX.symm (cX (Point.map j u)) ∈ Point.overOpen (j.left ''ᵁ V) := by
      rw [hleft]
      change (Point.map j u).underlying ∈ j.left ''ᵁ V
      rw [Point.underlying_map]
      exact ⟨u.underlying, huV, rfl⟩
    refine (analyticAt_localChart_symm_evaluate X d (Point.map j u) (cX.map_source hx)
      (j.left ''ᵁ V) ((j.left.appIso V).inv t) hmem).congr ?_
    filter_upwards [hcomp] with w hw
    have hpre : j.left ⁻¹ᵁ (j.left ''ᵁ V) = V := Scheme.Hom.preimage_image_eq _ _
    have heval : ∀ (V' : U.left.Opens) (h : V' = V) (y : ComplexPoint U),
        Point.evaluate V' (U.left.presheaf.map (eqToHom h).op t) y = Point.evaluate V t y := by
      intro V' h y
      subst h
      simp
    change Point.evaluate (j.left ''ᵁ V) ((j.left.appIso V).inv t) (cX.symm w) = cU (s (cX.symm w)) i
    conv_lhs => rw [← hw.2]
    rw [Point.evaluate_map, localChart_apply_component_eq_evaluate U d u _ hw.1 i]
    have happ : j.left.app (j.left ''ᵁ V) ((j.left.appIso V).inv t) =
        U.left.presheaf.map (eqToHom hpre).op t :=
      j.left.appIso_inv_app_apply V t
    rw [happ]
    exact heval _ hpre _
  refine contMDiffAt_iff.2 ⟨hs, ?_⟩
  have hSource : chartAt (Fin d → ℂ) (Point.map j u) = cX := rfl
  have hTarget : chartAt (Fin d → ℂ) (s (Point.map j u)) = cU := by
    rw [hsu]
    rfl
  convert han.contDiffAt.contDiffWithinAt
  · rw [extChartAt_coe, extChartAt_coe_symm, hSource, hTarget]
    simp [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
  · rw [extChartAt_coe, hSource]
    simp [modelWithCornersSelf_coe]

/-- A holomorphic chart of an open subscheme of the same dimension is a holomorphic chart of the
ambient scheme. -/
@[blueprint "HodgeAtoms.capLocalization_chartPush"]
theorem capLocalization_chartPush (U X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [SmoothOfRelativeDimension d U.hom] [SmoothOfRelativeDimension d X.hom] (j : U ⟶ X)
    [IsOpenImmersion j.left] (e : OpenPartialHomeomorph (ComplexPoint U) (Fin d → ℂ))
    (he : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω e e.source)
    (he' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω e.symm e.target)
    (u : ComplexPoint U) (hu : u ∈ e.source) :
    ∃ φ : OpenPartialHomeomorph (ComplexPoint X) (Fin d → ℂ),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X) ∧
      Point.map j u ∈ φ.source ∧ φ (Point.map j u) = e u ∧ φ.target ⊆ e.target ∧
      ∀ w, φ.symm w = Point.map j (e.symm w) := by
  have hj := (pointMap_isOpenEmbedding_and_range j).1
  have : Nonempty (ComplexPoint U) := ⟨u⟩
  let jh : OpenPartialHomeomorph (ComplexPoint U) (ComplexPoint X) :=
    hj.toOpenPartialHomeomorph (Point.map j)
  have hjh : ∀ y, jh y = Point.map j y := fun _ => rfl
  have hsymm : ∀ y, jh.symm (Point.map j y) = y := fun y =>
    hj.toOpenPartialHomeomorph_left_inv (f := Point.map j)
  have htarget : jh.target = Set.range (Point.map j) := hj.toOpenPartialHomeomorph_target _
  have hinv : ∀ x ∈ jh.target,
      ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω jh.symm x := by
    intro x hx
    have hxj := hx
    rw [htarget] at hxj
    obtain ⟨y, rfl⟩ := hxj
    refine capLoc_contMDiffAt_inverse U X d j jh.symm y (jh.continuousAt_symm hx) (hsymm y) ?_
    filter_upwards [jh.open_target.mem_nhds hx] with x' hx'
    exact jh.right_inv hx'
  refine ⟨jh.symm.trans e, ?_, ?_, ?_, ?_, fun w => rfl⟩
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · intro x hx
      rw [OpenPartialHomeomorph.trans_source] at hx
      have h1 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω e (jh.symm x) :=
        he.contMDiffAt (e.open_source.mem_nhds hx.2)
      exact (h1.comp x (hinv x hx.1)).contMDiffWithinAt
    · intro w hw
      rw [OpenPartialHomeomorph.trans_target] at hw
      have h1 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω e.symm w :=
        he'.contMDiffAt (e.open_target.mem_nhds hw.1)
      have h2 := complexPoint_map_contMDiff U X j d d (e.symm w)
      exact (h2.comp w h1).contMDiffWithinAt
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · change Point.map j u ∈ jh.target
      rw [htarget]
      exact ⟨u, rfl⟩
    · change jh.symm (Point.map j u) ∈ e.source
      rw [hsymm]
      exact hu
  · change e (jh.symm (Point.map j u)) = e u
    rw [hsymm]
  · rw [OpenPartialHomeomorph.trans_target]
    exact Set.inter_subset_left

/-- The flattening chart of a closed immersion can be restricted so that it is holomorphic in
both directions, after any linear change of coordinates. -/
@[blueprint "HodgeAtoms.capLocalization_flattening"]
theorem capLocalization_flattening (U Z : Over (Spec (CommRingCat.of ℂ))) (q : Z ⟶ U)
    [IsClosedImmersion q.left] (k d : ℕ) [SmoothOfRelativeDimension k Z.hom]
    [SmoothOfRelativeDimension d U.hom] (z : ComplexPoint Z)
    (L : ((Fin k → ℂ) × (Fin (d - k) → ℂ)) ≃L[ℂ] (Fin d → ℂ)) :
    ∃ e : OpenPartialHomeomorph (ComplexPoint U) ((Fin k → ℂ) × (Fin (d - k) → ℂ)),
      Point.map q z ∈ e.source ∧
      (∀ y, e y = smoothClosedSupportRestrictionChart U Z q k d z ⊤ y) ∧
      (∀ v ∈ e.target, e.symm v = (smoothClosedSupportRestrictionChart U Z q k d z ⊤).symm v) ∧
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (e.transHomeomorph L.toHomeomorph) (e.transHomeomorph L.toHomeomorph).source ∧
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (e.transHomeomorph L.toHomeomorph).symm (e.transHomeomorph L.toHomeomorph).target := by
  let e := closedImmersionHolomorphicFlatteningChart U Z q k d z
  let c := localChart U d (Point.map q z)
  let T := closedImmersionNormalCoordinateChange U Z q k d z
  have he : ∀ y, e y = T (c y) := fun _ => rfl
  have hesymm : ∀ v, e.symm v = c.symm (T.symm v) := fun _ => rfl
  have hsrc : ∀ y ∈ e.source, y ∈ c.source ∧ c y ∈ T.biAnalyticLocus ∧
      y ∈ (closedImmersionStandardFlatteningChart U Z q k d z).source := by
    intro y hy
    exact ⟨hy.1.1, hy.1.2.2, hy.2⟩
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint U) :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω) (Point.map q z)
  have hstd : ∀ y, e y = smoothClosedSupportRestrictionChart U Z q k d z ⊤ y := fun y =>
    closedImmersionHolomorphicFlatteningChart_apply U Z q k d z y
  refine ⟨e, closedImmersionHolomorphicFlatteningChart_mem_source U Z q k d z, hstd, ?_, ?_, ?_⟩
  · intro v hv
    have hy := e.map_target hv
    have h1 : smoothClosedSupportRestrictionChart U Z q k d z ⊤ (e.symm v) = v := by
      rw [← hstd, e.right_inv hv]
    have h2 : e.symm v ∈ (smoothClosedSupportRestrictionChart U Z q k d z ⊤).source :=
      ⟨(hsrc _ hy).2.2, trivial⟩
    have h3 := (smoothClosedSupportRestrictionChart U Z q k d z ⊤).left_inv h2
    rw [h1] at h3
    exact h3.symm
  · intro y hy
    have hy' : y ∈ e.source := hy
    obtain ⟨h1, h2, -⟩ := hsrc y hy'
    have hT : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (fun w => L (T w)) (c y) :=
      (L.analyticAt (T (c y)) |>.comp h2.1).contDiffAt.contMDiffAt
    have hcy : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω c y :=
      (contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt (c.open_source.mem_nhds h1)
    exact (hT.comp y hcy).contMDiffWithinAt
  · intro w hw
    have hv : L.symm w ∈ e.target := hw
    obtain ⟨h1, h2, -⟩ := hsrc _ (e.map_target hv)
    have hTv : T (c (e.symm (L.symm w))) = L.symm w := by
      rw [← he, e.right_inv hv]
    have hTsymm : T.symm (L.symm w) = c (e.symm (L.symm w)) :=
      (congrArg T.symm hTv).symm.trans (T.left_inv h2.2.1)
    have hTa : AnalyticAt ℂ T.symm (L.symm w) := by
      have h := h2.2.2
      change AnalyticAt ℂ T.symm (T (c (e.symm (L.symm w)))) at h
      rwa [hTv] at h
    have hT : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (fun w => T.symm (L.symm w)) w :=
      (hTa.comp (L.symm.analyticAt w)).contDiffAt.contMDiffAt
    have hct : T.symm (L.symm w) ∈ c.target := by
      rw [hTsymm]
      exact c.map_source h1
    have hcy : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω c.symm (T.symm (L.symm w)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds hct)
    exact (hcy.comp w hT).contMDiffWithinAt

/-- Near the selected point, the flattening chart sends the closed subscheme to its own chart. -/
@[blueprint "HodgeAtoms.capLocalization_flattening_support"]
theorem capLocalization_flattening_support (U Z : Over (Spec (CommRingCat.of ℂ))) (q : Z ⟶ U)
    [IsClosedImmersion q.left] (k d : ℕ) [SmoothOfRelativeDimension k Z.hom]
    [SmoothOfRelativeDimension d U.hom] (z : ComplexPoint Z) :
    ∀ᶠ w in 𝓝 z, smoothClosedSupportRestrictionChart U Z q k d z ⊤ (Point.map q w) =
      (localChart Z k z w, 0) := by
  let ζ := localChart Z k z
  let N := closedImmersionNormalChart U Z q k d z
  have hz : z ∈ ζ.source := mem_localChart_source Z k z
  have h1 : ∀ᶠ w in 𝓝 z, w ∈ ζ.source := ζ.open_source.mem_nhds hz
  have hcont : ContinuousAt (fun w => (ζ w, (0 : (closedImmersionDerivativeProjection
      U Z q k d z).ker))) z := (ζ.continuousAt hz).prodMk continuousAt_const
  have h2 : ∀ᶠ w in 𝓝 z, (ζ w, (0 : (closedImmersionDerivativeProjection
      U Z q k d z).ker)) ∈ N.source :=
    hcont.preimage_mem_nhds (N.open_source.mem_nhds
      (closedImmersionNormalChart_mem_source U Z q k d z))
  filter_upwards [h1, h2] with w hw hwN
  have hN : N (ζ w, 0) = localChart U d (Point.map q z) (Point.map q w) := by
    have h := closedImmersionNormalChart_apply U Z q k d z (ζ w, 0)
    rw [ZeroMemClass.coe_zero, add_zero] at h
    refine h.trans ?_
    change localChart U d (Point.map q z) (Point.map q (ζ.symm (ζ w))) = _
    rw [ζ.left_inv hw]
  have hF : closedImmersionFlatteningChart U Z q k d z (Point.map q w) = (ζ w, 0) := by
    rw [closedImmersionFlatteningChart_apply, ← hN]
    exact N.left_inv hwN
  change closedImmersionStandardFlatteningChart U Z q k d z (Point.map q w) = (ζ w, 0)
  rw [closedImmersionStandardFlatteningChart_apply, hF, map_zero]

end HodgeAtoms
