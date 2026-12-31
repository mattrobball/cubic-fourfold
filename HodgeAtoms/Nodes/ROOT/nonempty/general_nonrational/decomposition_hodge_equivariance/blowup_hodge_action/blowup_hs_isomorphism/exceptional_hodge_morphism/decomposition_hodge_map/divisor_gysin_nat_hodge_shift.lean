module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat
public import TauCeti.Geometry.Manifold.ContMDiff.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_internal.hodge_decomposition_components_internal_clopen_native.component_data
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.clopen_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.point_map_open_embedding

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct Manifold

namespace HodgeAtoms

/-- The Gysin pushforward along a morphism from a smooth projective variety of codimension
one, with possibly several connected components, shifts Hodge bidegrees by `(1, 1)`. -/
private theorem smoothDivisorGysin_hodgeShift
    {D X : Over (Spec (CommRingCat.of ℂ))} (j : D ⟶ X)
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [Smooth D.hom] [IsProjective D.hom]
    (d : ℕ) (hd : 1 ≤ d)
    [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension (d - 1) D.hom]
    (k t : ℕ) (ht : t = k + 2 * 1) (hshift : k + 2 * d = t + 2 * (d - 1)) :
    let chartX := Classical.choose (complexChartTauOrientation d (ComplexPoint X))
    let oX := Classical.choose (Classical.choose_spec (complexChartTauOrientation d (ComplexPoint X)))
    let chartD := Classical.choose (complexChartTauOrientation (d - 1) (ComplexPoint D))
    let oD := Classical.choose
      (Classical.choose_spec (complexChartTauOrientation (d - 1) (ComplexPoint D)))
    letI : ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint X) := chartX
    letI : ChartedSpace (Fin (2 * (d - 1)) → ℝ) (ComplexPoint D) := chartD
    ∀ (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ (TopCat.of (ComplexPoint D)) k)),
      (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint D)) i : Type))
          k).baseChange ℂ ξ ∈ (smoothProjectiveBettiHodgeStructure D).piece (a, b) →
      (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint X)) i : Type))
          t).baseChange ℂ
        ((complexOrientedGysinPushforwardNat ℚ (2 * (d - 1)) (2 * d) (ComplexPoint D)
          (ComplexPoint X) oD oX (TopCat.ofHom (Point.continuousMap j)) k t hshift).baseChange ℂ
            ξ) ∈ (smoothProjectiveBettiHodgeStructure X).piece (a + 1, b + 1) := by
  intro chartX oX chartD oD a b ξ hξ
  classical
  letI : ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint X) := chartX
  letI : ChartedSpace (Fin (2 * (d - 1)) → ℝ) (ComplexPoint D) := chartD
  subst ht
  obtain ⟨r, Y, i, hint, hsm, hproj, himm, h1, h2, h3⟩ :=
    Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.componentData_exists
      D
  have hop : ∀ c, IsOpenImmersion (i c).left := fun c => (himm c).1
  have hdim : ∀ c, SmoothOfRelativeDimension (d - 1) (Y c).hom := by
    intro c
    have h : SmoothOfRelativeDimension (0 + (d - 1)) ((i c).left ≫ D.hom) := inferInstance
    rw [Over.w, Nat.zero_add] at h
    exact h
  have hrange : ∀ c, Set.range (Point.map (i c)) = Point.overOpen (i c).left.opensRange :=
    fun c => (pointMap_isOpenEmbedding_and_range (i c)).2
  have hdisj : ∀ a b x y, Point.map (i a) x = Point.map (i b) y → a = b := by
    intro a b x y h
    by_contra hab
    refine h3 a b hab ?_
    have hz : (i a).left.base x.underlying = (i b).left.base y.underlying := by
      have := congrArg (fun p => p.underlying) h
      simpa only [Point.underlying_map] using this
    obtain ⟨xa, ha⟩ := h1 a
    obtain ⟨xb, hb⟩ := h1 b
    have hza : (i a).left.base x.underlying ∈ connectedComponent xa := ha ▸ ⟨x.underlying, rfl⟩
    have hzb : (i a).left.base x.underlying ∈ connectedComponent xb :=
      hb ▸ hz.symm ▸ ⟨y.underlying, rfl⟩
    rw [ha, hb, connectedComponent_eq hza, connectedComponent_eq hzb]
  have hcover : ∀ y, ∃ a x, Point.map (i a) x = y := by
    intro y
    obtain ⟨a, ha⟩ := h2 y.underlying
    have hy : y ∈ Set.range (Point.map (i a)) := by
      rw [hrange a]
      change y.underlying ∈ Set.range (i a).left.base
      rw [ha]
      exact mem_connectedComponent
    exact ⟨a, hy⟩
  let chartY : ∀ c, ChartedSpace (Fin (2 * (d - 1)) → ℝ) (ComplexPoint (Y c)) := fun c =>
    Classical.choose (complexChartTauOrientation (d - 1) (ComplexPoint (Y c)))
  letI := chartY
  have hsum := fun α => complexOrientedGysinPushforwardNat_eq_sum_components (d - 1) (2 * d) D Y i
    hdisj hcover oD
    (Classical.choose_spec (Classical.choose_spec
      (complexChartTauOrientation (d - 1) (ComplexPoint D))))
    (fun c => Classical.choose (Classical.choose_spec
      (complexChartTauOrientation (d - 1) (ComplexPoint (Y c)))))
    (fun c => Classical.choose_spec (Classical.choose_spec
      (complexChartTauOrientation (d - 1) (ComplexPoint (Y c)))))
    (ComplexPoint X) oX (TopCat.ofHom (Point.continuousMap j)) k (k + 2 * 1) hshift α
  let res : ∀ c, Cohomology ℚ (TopCat.of (ComplexPoint D)) k →ₗ[ℚ]
      Cohomology ℚ (TopCat.of (ComplexPoint (Y c))) k := fun c =>
    cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap (i c)))
  let g : ∀ c, Cohomology ℚ (TopCat.of (ComplexPoint (Y c))) k →ₗ[ℚ]
      Cohomology ℚ (TopCat.of (ComplexPoint X)) (k + 2 * 1) := fun c =>
    complexOrientedGysinPushforwardNat ℚ (2 * (d - 1)) (2 * d) (ComplexPoint (Y c))
      (ComplexPoint X) (Classical.choose (Classical.choose_spec
        (complexChartTauOrientation (d - 1) (ComplexPoint (Y c))))) oX
      (TopCat.ofHom (Point.continuousMap (i c ≫ j))) k (k + 2 * 1) hshift
  have hcomp : ∀ c, TopCat.ofHom (Point.continuousMap (i c ≫ j)) =
      TopCat.ofHom (Point.continuousMap (i c)) ≫ TopCat.ofHom (Point.continuousMap j) := by
    intro c
    refine TopCat.hom_ext (ContinuousMap.ext fun x => ?_)
    exact Point.map_comp_apply (i c) j x
  have hsum' : complexOrientedGysinPushforwardNat ℚ (2 * (d - 1)) (2 * d) (ComplexPoint D)
      (ComplexPoint X) oD oX (TopCat.ofHom (Point.continuousMap j)) k (k + 2 * 1) hshift =
      ∑ c, (g c).comp (res c) := by
    refine LinearMap.ext fun α => ?_
    rw [LinearMap.sum_apply]
    refine (hsum α).trans (Finset.sum_congr rfl fun c _ => ?_)
    simp only [g, res, hcomp, LinearMap.comp_apply]
  have hbc : (∑ c, (g c).comp (res c)).baseChange ℂ = ∑ c, ((g c).comp (res c)).baseChange ℂ :=
    map_sum (LinearMap.baseChangeHom ℚ ℂ _ _) _ _
  rw [hsum', hbc, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hξc : (DirectSum.lof ℚ ℕ (fun n => (Cohomology ℚ (TopCat.of (ComplexPoint (Y c))) n : Type))
        k).baseChange ℂ ((res c).baseChange ℂ ξ) ∈
      (smoothProjectiveBettiHodgeStructure (Y c)).piece (a, b) := by
    rw [smoothProjectiveBettiHodgeStructure_piece] at hξ ⊢
    rw [componentwiseBettiIntegral]
    unfold componentwiseBettiHodgePiece at hξ
    simp only [Submodule.mem_iInf] at hξ
    have h := hξ (Y c) (i c) (himm c).1 (himm c).2 (hint c) (hsm c) (hproj c)
    have hl : (DirectSum.lmap (fun n => cohomologyMap ℚ n
          (TopCat.ofHom (Point.continuousMap (i c))))).comp
        (DirectSum.lof ℚ ℕ (fun n => (Cohomology ℚ (TopCat.of (ComplexPoint D)) n : Type)) k) =
        (DirectSum.lof ℚ ℕ (fun n => (Cohomology ℚ (TopCat.of (ComplexPoint (Y c))) n : Type))
          k).comp (res c) :=
      LinearMap.ext fun x => DirectSum.lmap_lof _ _ _
    rw [Submodule.mem_comap, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hl,
      LinearMap.baseChange_comp] at h
    exact h
  have h := inclusionGysin_hodgeShift (i c ≫ j) d 1 hd k a b ((res c).baseChange ℂ ξ) hξc
  simp only [Nat.cast_one] at h
  exact h

/-- Step of the divisor Gysin Hodge shift: in nonnegative degrees, the
degree-indexed Gysin pushforward sends the Hodge component of bidegree
`(a, b)` into the component of bidegree `(a + 1, b + 1)`. -/
@[blueprint "divisor_gysin_nat_hodge_shift"]
theorem divisorGysinNat_hodgeShift
    (d : ℕ) (hd : 1 ≤ d)
    {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of ℂ))
    (hY : «def.projective_variety» Y fY)
    [SmoothOfRelativeDimension d fY]
    (I : Y.IdealSheafData) (hCart : I.IsEffectiveCartier)
    [SmoothOfRelativeDimension (d - 1) (I.subschemeι ≫ fY)]
    (n : ℤ) :
    let nD : ℕ := 2 * (d - 1)
    let nY : ℕ := 2 * d
    let YY : Over (Spec (CommRingCat.of ℂ)) := Over.mk fY
    let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fY)
    let hPD : IsProjective (I.subschemeι ≫ fY) := by
      obtain ⟨P⟩ := hY.2.nonempty_presentation
      letI : IsClosedImmersion I.subschemeι := by infer_instance
      letI : IsClosedImmersion P.immersion := P.isClosedImmersion
      exact ⟨⟨P.ambientDimension, I.subschemeι ≫ P.immersion,
        by rw [Category.assoc, P.immersion_toBase]⟩⟩
    letI : IsProjective YY.hom := by dsimp [YY]; exact hY.2
    letI : SmoothOfRelativeDimension d YY.hom := by dsimp [YY]; infer_instance
    let hT2Y : T2Space (ComplexPoint YY) := inferInstance
    let hCompactY : CompactSpace (ComplexPoint YY) := inferInstance
    letI : IsProjective YD.hom := by dsimp [YD]; exact hPD
    letI : SmoothOfRelativeDimension (d - 1) YD.hom := by dsimp [YD]; infer_instance
    let hT2D : T2Space (ComplexPoint YD) := by
      letI : IsClosedImmersion I.subschemeι := by infer_instance
      infer_instance
    let hCompactD : CompactSpace (ComplexPoint YD) := by
      letI : IsClosedImmersion I.subschemeι := by infer_instance
      infer_instance
    let hCD := complexChartTauOrientation (d - 1) (ComplexPoint YD)
    let chartD := Classical.choose hCD
    let oD := Classical.choose (Classical.choose_spec hCD)
    let hCY := complexChartTauOrientation d (ComplexPoint YY)
    let chartY := Classical.choose hCY
    let oY := Classical.choose (Classical.choose_spec hCY)
    let jOver : YD ⟶ YY := Over.homMk I.subschemeι (by dsimp [YY, YD])
    let TD : TopCat := TopCat.of (ComplexPoint YD)
    let TY : TopCat := TopCat.of (ComplexPoint YY)
    let jTop : TD ⟶ TY := TopCat.ofHom (Point.continuousMap jOver)
    letI : AlgebraicGeometry.IsIntegral Y := hY.1
    letI : IsProjective YY.hom := by
      dsimp [YY]
      exact hY.2
    letI : Smooth YY.hom := by
      dsimp [YY]
      exact SmoothOfRelativeDimension.smooth (n := d) (f := fY)
    letI : IsProjective YD.hom := by
      dsimp [YD]
      exact hPD
    letI : Smooth YD.hom := by
      dsimp [YD]
      exact SmoothOfRelativeDimension.smooth (n := d - 1) (f := I.subschemeι ≫ fY)
    letI : T2Space (ComplexPoint YD) := hT2D
    letI : CompactSpace (ComplexPoint YD) := hCompactD
    letI : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD) := chartD
    letI : T2Space (ComplexPoint YY) := hT2Y
    letI : CompactSpace (ComplexPoint YY) := hCompactY
    letI : ChartedSpace (Fin nY → ℝ) (ComplexPoint YY) := chartY
    let HtotD := ⨁ k : ℕ, (Cohomology ℚ TD k : Type)
    let HtotY := ⨁ k : ℕ, (Cohomology ℚ TY k : Type)
    letI : FiniteDimensional ℚ HtotD := (componentwiseBettiHodgeFacts YD).1
    letI : FiniteDimensional ℚ HtotY := (componentwiseBettiHodgeFacts YY).1
    let HD : RationalHodgeStructure HtotD := smoothProjectiveBettiHodgeStructure YD
    let HY : RationalHodgeStructure HtotY := smoothProjectiveBettiHodgeStructure YY
    ∀ hn : 0 ≤ n,
      let hshift : n.toNat + nY = (n + 2).toNat + nD := by
        dsimp [nD, nY]
        omega
      let gN : Cohomology ℚ TD n.toNat →ₗ[ℚ] Cohomology ℚ TY (n + 2).toNat :=
        complexOrientedGysinPushforwardNat ℚ nD nY (ComplexPoint YD) (ComplexPoint YY)
          oD oY jTop n.toNat (n + 2).toNat hshift
      ∀ (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ TD n.toNat)),
        (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ TD k : Type)) n.toNat).baseChange ℂ ξ ∈
            HD.piece (a, b) →
          (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ TY k : Type)) (n + 2).toNat).baseChange ℂ
              (gN.baseChange ℂ ξ) ∈
            HY.piece (a + 1, b + 1) := by
  refine fun hn a b ξ hξ => ?_
  have : AlgebraicGeometry.IsIntegral (Over.mk fY).left := hY.1
  have : IsProjective (Over.mk fY).hom := hY.2
  have : SmoothOfRelativeDimension d (Over.mk fY).hom :=
    inferInstanceAs (SmoothOfRelativeDimension d fY)
  have : Smooth (Over.mk fY).hom := SmoothOfRelativeDimension.smooth (n := d) (f := fY)
  have : SmoothOfRelativeDimension (d - 1) (Over.mk (I.subschemeι ≫ fY)).hom :=
    inferInstanceAs (SmoothOfRelativeDimension (d - 1) (I.subschemeι ≫ fY))
  have : Smooth (Over.mk (I.subschemeι ≫ fY)).hom :=
    SmoothOfRelativeDimension.smooth (n := d - 1) (f := I.subschemeι ≫ fY)
  have : IsProjective (Over.mk (I.subschemeι ≫ fY)).hom := by
    obtain ⟨P⟩ := hY.2.nonempty_presentation
    have : IsClosedImmersion P.immersion := P.isClosedImmersion
    exact ⟨⟨P.ambientDimension, I.subschemeι ≫ P.immersion,
      by rw [Category.assoc, P.immersion_toBase]; rfl⟩⟩
  have ht : (n + 2).toNat = n.toNat + 2 * 1 := by omega
  have hshift : n.toNat + 2 * d = (n + 2).toNat + 2 * (d - 1) := by omega
  exact smoothDivisorGysin_hodgeShift (D := Over.mk (I.subschemeι ≫ fY)) (X := Over.mk fY)
    (Over.homMk I.subschemeι rfl) d hd n.toNat (n + 2).toNat ht hshift a b ξ hξ

end HodgeAtoms
