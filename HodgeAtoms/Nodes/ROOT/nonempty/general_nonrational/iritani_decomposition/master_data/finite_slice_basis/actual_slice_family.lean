module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability
public import Mathlib.Tactic.Choose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum Manifold ContDiff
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

local notation "Hℂ" =>
  fun (B : TopCat) (q : ℕ) =>
    B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f q).hom
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
set_option maxHeartbeats 1200000 in
/-- Iritani's two families of slice classes and their complex linear span.
The exceptional family is graded by the degree of its input, plus twice the
hyperplane exponent and the divisor Gysin shift. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family"]
def actualSliceFamily
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (_hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (_hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I]))) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    let H := fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) q)
    (∀ q, ιX q → H q) × (∀ q (l : Fin (r - 1)), ιZ q → H (2 * l.val + q + 2)) ×
      Submodule ℂ (⨁ k, H k) := by
  classical
  let Ambient := ComplexPoint W[X,I]
  let Divisor := ComplexPoint D̂[X,I]
  let Source := ComplexPoint X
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
  letI : MulAction ℂˣ Source :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ Source := ⟨continuous_snd⟩
  letI : MulAction ℂˣ Center :=
    { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ Center := ⟨continuous_snd⟩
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
  let φB (s : ℕ) := borelApproximationMap (Point.continuousMap φ) hφ s ≫
    finiteModelProjection Source (fun _ _ => rfl) s
  let πB (s : ℕ) := borelApproximationMap (Point.continuousMap π) hπ s ≫
    finiteModelProjection Center (fun _ _ => rfl) s
  choose n hD hW hstages using degenerationBorelStageComplexGeometry X hX I r hr hcodim g h
  let push (k : ℕ) : borelCohomology (ModuleCat.of ℂ ℂ) Divisor k ⟶ borelCohomology (ModuleCat.of ℂ ℂ) Ambient (k + 2) := by
    choose dT2 dCompact wT2 wCompact dCharts wCharts hStage using hstages (k + 2)
    letI : T2Space (borelApproximation Divisor (k + 2)) := dT2
    letI : CompactSpace (borelApproximation Divisor (k + 2)) := dCompact
    letI : T2Space (borelApproximation Ambient (k + 2)) := wT2
    letI : CompactSpace (borelApproximation Ambient (k + 2)) := wCompact
    letI : ChartedSpace (Fin (n + (k + 2)) → ℂ) (borelApproximation Divisor (k + 2)) := dCharts
    letI : ChartedSpace (Fin (n + (k + 2) + 1) → ℂ) (borelApproximation Ambient (k + 2)) := wCharts
    letI : IsManifold 𝓘(ℂ, Fin (n + (k + 2)) → ℂ) ω
        (borelApproximation Divisor (k + 2)) := hStage.1
    letI : IsManifold 𝓘(ℂ, Fin (n + (k + 2) + 1) → ℂ) ω
        (borelApproximation Ambient (k + 2)) := hStage.2.1
    choose dReal dOrientation _ using complexChartTauOrientation (n + (k + 2))
      (borelApproximation Divisor (k + 2))
    choose wReal wOrientation _ using complexChartTauOrientation (n + (k + 2) + 1)
      (borelApproximation Ambient (k + 2))
    letI := dReal
    letI := wReal
    exact equivariantComplexGysinPushforward k (n + (k + 2)) dOrientation wOrientation
      (Point.continuousMap j) h.analyticInclusion_equivariant
      (finiteBorelCohomologyStability Divisor k (k + 2) k (by omega) (by omega))
  let H := fun k : ℕ => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Ambient k)
  let cX (q : ℕ) (i : ιX q) : H q := pull (φB q) q (bX q i)
  let cZ (q : ℕ) (l : Fin (r - 1)) (i : ιZ q) : H (2 * l.val + q + 2) := by
    let k := 2 * l.val + q
    refine (push k).hom ?_
    by_cases hl : l.val = 0
    · have hzero : k = q := by simp [k, hl]
      exact hzero.symm ▸ (pull (πB q) q (bZ q i) : borelCohomology (ModuleCat.of ℂ ℂ) Divisor q)
    · have hk : 2 ≤ k := by
        dsimp [k]
        omega
      let restriction := pull (finiteModelInclusion Divisor 2 k hk) 2
      let liftP := (LinearEquiv.ofBijective restriction
        (finiteBorelCohomologyStability Divisor 2 k 2 hk (by decide))).symm
      let B := borelApproximation Divisor k
      let pPower := (singularCohomologyCupPower B (liftP h.pHat)).val l.val
      exact B.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl pPower
        (pull (πB k) q (bZ q i))
  exact (cX, cZ, Submodule.span ℂ
    (Set.range (fun i : Σ q, ιX q => DirectSum.lof ℂ ℕ H i.1 (cX i.1 i.2)) ∪
      Set.range (fun i : Σ q, Fin (r - 1) × ιZ q =>
        DirectSum.lof ℂ ℕ H _ (cZ i.1 i.2.1 i.2.2))))

end HodgeAtoms
