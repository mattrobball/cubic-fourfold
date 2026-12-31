module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import Mathlib.Tactic.Choose
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" => Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

/-- The composite `ĵ_* π̂^*` of pullback along the exceptional projection
`π̂ : D̂ → Z` and the codimension-one equivariant Gysin pushforward along the
exceptional divisor inclusion `ĵ : D̂ → W` of the master blowup, on complex Borel
cohomology. The Gysin maps are the degree-wise maps of
`equivariantComplexGysinPushforward` assembled over the graded direct sum, at the
finite Borel stages supplied by the sealed `degenerationBorelStageGeometryData`, with
the sealed orientations `complexChartTauOrientationData`. -/
@[blueprint "master_borel_exceptional_gysin_pullback"]
def masterBorelExceptionalGysinPullback
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ →ₗ[ℂ]
      BorelCohomologyRing (ComplexPoint W[X,I]) ℂ := by
  classical
  let Ambient := ComplexPoint W[X,I]
  let Divisor := ComplexPoint D̂[X,I]
  let Center := ComplexPoint Z[X,I]
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) Ambient :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ Ambient :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) Divisor :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ Divisor :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI : MulAction ℂˣ Center :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ Center)
  letI := trivialTorusAction_continuousSMul Center
  let Source := ComplexPoint X
  letI : MulAction ℂˣ Source :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ Source)
  letI := trivialTorusAction_continuousSMul Source
  let φhat : W[X,I] ⟶ X ⊗ Pline := masterBlowupBlowdown X I
  let φ : W[X,I] ⟶ X := φhat ≫ fst X Pline
  let j : D̂[X,I] ⟶ W[X,I] := masterBlowupExceptionalι X I
  let iZ : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  let πScheme : (E[X,I]).subscheme ⟶ I.subscheme :=
    ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom ≫
      Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι ≫ g.centerIso.hom
  have centerOver : g.centerIso.hom ≫ I.subschemeι =
      (C[X,I]).subschemeι ≫ (fst X Pline).left := by
    have he : (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
    simpa only [Category.assoc, he, Category.comp_id] using
      congrArg (fun u => u ≫ (fst X Pline).left) g.centerIso_over
  have projectionOver : πScheme ≫ I.subschemeι = j.left ≫ φ.left := by
    let e := ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom
    let sndC := Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let fstC := Limits.pullback.fst (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let p := (fst X Pline).left
    have hs : sndC ≫ g.centerIso.hom ≫ I.subschemeι =
        fstC ≫ (C[X,I]).blowUpπ ≫ p := by
      rw [centerOver]
      dsimp only [sndC, fstC]
      rw [Limits.pullback.condition_assoc]
    have hassoc : πScheme ≫ I.subschemeι = e ≫ sndC ≫ g.centerIso.hom ≫ I.subschemeι := by
      change (e ≫ sndC ≫ g.centerIso.hom) ≫ I.subschemeι = _
      simp only [Category.assoc]
    rw [hassoc, hs, ← Category.assoc e fstC]
    have hef : e ≫ fstC = (E[X,I]).subschemeι :=
      (C[X,I]).comapIso_hom_fst (C[X,I]).blowUpπ
    rw [hef]
    change (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ p = j.left ≫ φhat.left ≫ p
    simp [j, φhat, masterBlowupExceptionalι_left, masterBlowupBlowdown_left]
  let π : D̂[X,I] ⟶ Z[X,I] := Over.homMk πScheme (by
    change πScheme ≫ I.subschemeι ≫ X.hom = (D̂[X,I]).hom
    rw [← Category.assoc, projectionOver, Category.assoc, φ.w, j.w])
  have hφ : ∀ (t : ℂˣ) (w : Ambient), Point.continuousMap φ (t • w) =
      t • Point.continuousMap φ w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map φ (t • w) = Point.map φ w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
      φhat ≫ fst X Pline = w ≫ φhat ≫ fst X Pline
    have he : g.action.smul ≫ φhat = ((T).X ◁ φhat) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ fst X Pline = snd (T).X (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ φhat) ≫ fst X Pline := by simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  have hπ : ∀ (t : ℂˣ) (y : Divisor), Point.continuousMap π (t • y) =
      t • Point.continuousMap π y := by
    intro t y
    have hi : π ≫ iZ = j ≫ φ := by
      apply Over.OverMorphism.ext
      exact projectionOver
    apply Over.OverMorphism.ext
    apply (cancel_mono I.subschemeι).1
    change ((Point.map π (t • y)) ≫ iZ).left = ((Point.map π y) ≫ iZ).left
    change (((t • y) ≫ π) ≫ iZ).left = ((y ≫ π) ≫ iZ).left
    simp only [Category.assoc, hi]
    change (Point.continuousMap φ (Point.continuousMap j (t • y))).left =
      (Point.continuousMap φ (Point.continuousMap j y)).left
    rw [h.analyticInclusion_equivariant, hφ]
    rfl
  let stage := degenerationBorelStageGeometryData X hX I r hr hcodim g h
  refine (DirectSum.toModule ℂ ℕ _ fun k => ?_).comp
    (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap π) hπ).toLinearMap
  let data := stage.2.2.2 (k + 2)
  letI : T2Space (borelApproximation Divisor (k + 2)) := data.1
  letI : CompactSpace (borelApproximation Divisor (k + 2)) := data.2.1
  letI : T2Space (borelApproximation Ambient (k + 2)) := data.2.2.1
  letI : CompactSpace (borelApproximation Ambient (k + 2)) := data.2.2.2.1
  letI : ChartedSpace (Fin (stage.1 + (k + 2)) → ℂ) (borelApproximation Divisor (k + 2)) :=
    data.2.2.2.2.1
  letI : ChartedSpace (Fin (stage.1 + (k + 2) + 1) → ℂ)
      (borelApproximation Ambient (k + 2)) := data.2.2.2.2.2.1
  letI : IsManifold 𝓘(ℂ, Fin (stage.1 + (k + 2)) → ℂ) ω
      (borelApproximation Divisor (k + 2)) := data.2.2.2.2.2.2.1
  letI : IsManifold 𝓘(ℂ, Fin (stage.1 + (k + 2) + 1) → ℂ) ω
      (borelApproximation Ambient (k + 2)) := data.2.2.2.2.2.2.2.1
  letI := complexChartRealCharts (stage.1 + (k + 2)) (borelApproximation Divisor (k + 2))
  letI := complexChartRealCharts (stage.1 + (k + 2) + 1) (borelApproximation Ambient (k + 2))
  exact (DirectSum.lof ℂ ℕ _ (k + 2)).comp
    (equivariantComplexGysinPushforward k (stage.1 + (k + 2))
      (complexChartTauOrientationData (stage.1 + (k + 2))
        (borelApproximation Divisor (k + 2)))
      (complexChartTauOrientationData (stage.1 + (k + 2) + 1)
        (borelApproximation Ambient (k + 2)))
      (Point.continuousMap j) h.analyticInclusion_equivariant
      (finiteBorelCohomologyStability Divisor k (k + 2) k (by omega) (by omega))).hom

end HodgeAtoms
