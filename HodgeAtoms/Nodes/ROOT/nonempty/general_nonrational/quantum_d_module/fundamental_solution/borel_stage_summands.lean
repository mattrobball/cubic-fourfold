module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_associated_stage_variety
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The image of the marked fibre inclusions on effective numerical curve classes is closed
under taking effective summands. -/
theorem associatedBundle_effective_summands
    (W : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint W.over)] [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    {s : ℕ} {U B : Over S} {Y : Over B.left} {π : U ⟶ B}
    {cover : U ⊗ W.over ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint W.over) s}
    {G : Over S} {actU : G ⊗ U ⟶ U} {actW : G ⊗ W.over ⟶ W.over}
    (ha : IsAlgebraicAssociatedBundle actU actW π Y cover)
    (h : BorelAssociatedBundleChart s U W.over B Y π cover coordinates eB eY)
    [IsIntegral ((Over.map B.hom).obj Y).left] [IsProjective ((Over.map B.hom).obj Y).hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
      ((Over.map B.hom).obj Y).hom]
    [IsIntegral B.left] [IsProjective B.hom] [Smooth B.hom] :
    let V : SmoothProjectiveComplexVariety :=
      { scheme := ((Over.map B.hom).obj Y).left
        structureMap := ((Over.map B.hom).obj Y).hom
        smooth := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim W.over.left + s) _ }
    let p := fun w : ComplexPoint U => (Over.homMk (W.over.hom ≫ w.left) (by
      rw [Category.assoc, w.w]; exact Category.comp_id _) : W.over ⟶ U)
    let j : ComplexPoint U → (W.over ⟶ V.over) := fun w => lift (p w) (𝟙 W.over) ≫ cover
    ∀ (ι : effectiveNumericalCurveClasses W.structureMap →+
              effectiveNumericalCurveClasses V.structureMap),
      (∀ w : ComplexPoint U,
        IsPullback (j w).left W.structureMap Y.hom (w ≫ π).left ∧
        ∃ hcl : IsClosedImmersion (j w).left,
          @numericalInclusionPushforward W V (j w).left hcl (j w).w = ι) →
      ∀ (a b : effectiveNumericalCurveClasses V.structureMap)
        (d : effectiveNumericalCurveClasses W.structureMap),
        a + b = ι d → ∃ c e, a = ι c ∧ b = ι e := by
  intro V p j ι hι a b d hd
  let B' : SmoothProjectiveComplexVariety :=
    { scheme := B.left
      structureMap := B.hom
      smooth := ‹Smooth B.hom› }
  let q : V.over ⟶ B'.over := by
    refine Over.homMk Y.hom ?_
    change Y.hom ≫ B.hom = ((Over.map B.hom).obj Y).hom
    rw [Over.map_obj_hom]
  haveI hcompq : IsProper (q.left ≫ B'.structureMap) := by
    have hq : q.left ≫ B'.structureMap = V.structureMap := by
      change q.left ≫ B'.over.hom = V.over.hom
      exact q.w
    rw [hq]
    infer_instance
  haveI : IsProper q.left := IsProper.of_comp (f := q.left) (g := B'.structureMap)
  obtain ⟨L, hL⟩ : ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf B'.scheme,
      IsAmple B'.scheme L := by
    let _ : B'.scheme.Over S := ⟨B'.structureMap⟩
    have hGP : IsGrothendieckProjective (B'.scheme ↘ S) :=
      smoothProjectiveComplexVariety_isGrothendieckProjective B'
    exact projectiveHasAmpleInvertibleSheaf ℂ B'.scheme
  let ω : AmpleRealDivisorClass B'.scheme :=
    ⟨1, one_pos, fun _ => L, fun _ => hL, fun _ => 1, fun _ => one_pos⟩
  let hc : ∀ x : V.scheme, IsClosed ({q.left x} : Set B'.scheme) →
      ∃ (j' : W.over ⟶ V.over) (hj : IsClosedImmersion j'.left),
        x ∈ Set.range j'.left ∧
          @numericalInclusionPushforward W V j'.left hj j'.w = ι := by
    intro x hx
    have hxY : IsClosed ({Y.hom x} : Set B.left) := hx
    obtain ⟨w, hxw⟩ := associatedBundle_closed_fibre_cover
      (s := s) (U := U) (X := W.over) (B := B) (Y := Y) (π := π) (cover := cover)
      (coordinates := coordinates) (eB := eB) (eY := eY)
      (G := G) (actU := actU) (actX := actW) ha h x hxY
    obtain ⟨_, hcl, hnum⟩ := hι w
    exact ⟨j w, hcl, hxw, hnum⟩
  let v : Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ) :=
    ⟨fun _ => (1 : ℂ), by
      intro hzero
      exact one_ne_zero (congrFun hzero ⟨0, Nat.succ_pos s⟩)⟩
  let w₀ : ComplexPoint U := coordinates.symm v
  let u : S ⟶ B'.scheme := (w₀ ≫ π).left
  have hu : u ≫ B'.structureMap = 𝟙 S := (w₀ ≫ π).w
  haveI hcompu : IsProper (u ≫ B'.structureMap) := by
    rw [hu]
    constructor
  haveI : IsProper u := IsProper.of_comp (f := u) (g := B'.structureMap)
  obtain ⟨hpb₀, hcl₀, hnum₀⟩ := hι w₀
  letI : IsClosedImmersion (j w₀).left := hcl₀
  exact effective_fibre_summands (W := W) (V := V) (B := B')
    q L hL ω ι hc (j w₀) hnum₀ u hu hpb₀.w a b d hd

end HodgeAtoms
