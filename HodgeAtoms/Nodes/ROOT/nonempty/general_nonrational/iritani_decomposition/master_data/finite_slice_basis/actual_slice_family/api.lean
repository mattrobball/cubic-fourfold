module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import Mathlib.CategoryTheory.Action.Concrete
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Support
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
import TauCeti.CategoryTheory.Linear.Int
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.orientation_complex_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.center_restriction_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" =>
  Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "Hℂ" =>
  fun (B : TopCat) (q : ℕ) =>
    B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

/-- First projection formula for `actualSliceFamily`: the base slice class `c_i` is the
pullback of `bX q i` along the finite Borel map induced by `pr₁ ∘ φ̂` followed by the
finite model projection to `X`. -/
theorem actualSliceFamily_fst_apply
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
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I])))
    (q : ℕ) (i : ιX q) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    ∀ (hφ : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
        Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline) (t • w) =
          t • Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline) w),
      (actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).1 q i =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (borelApproximationMap
            (Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)) hφ q ≫
            finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q) q).hom (bX q i) := by
  intro hφ
  rfl

open AlgebraicTopology

attribute [local instance 2000] ModuleCat.instLinear

/-- Every exceptional slice class of `actualSliceFamily` is an equivariant complex
Gysin pushforward along the exceptional inclusion, for some finite Borel stage data
and some exceptional-divisor class: the defining push, with its own stage charts and
orientations retained as the existential witnesses. -/
theorem actualSliceFamily_snd_eq_equivariantPushforward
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
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I])))
    (q : ℕ) (l : Fin (r - 1)) (m : ιZ q) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    let k := 2 * l.val + q
    ∃ (N : ℕ) (dT2 : T2Space (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (dCompact : CompactSpace (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (wT2 : T2Space (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
      (wCompact : CompactSpace (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
      (dReal : ChartedSpace (Fin (2 * N) → ℝ)
        (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (wReal : ChartedSpace (Fin (2 * (N + 1)) → ℝ)
        (borelApproximation (ComplexPoint W[X,I]) (k + 2))),
      letI := dT2
      letI := dCompact
      letI := wT2
      letI := wCompact
      letI := dReal
      letI := wReal
      ∃ (oD : TauCeti.HomologicalOrientation
            (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)) (Fin (2 * N) → ℝ) (2 * N))
        (oW : TauCeti.HomologicalOrientation
            (borelApproximation (ComplexPoint W[X,I]) (k + 2)) (Fin (2 * (N + 1)) → ℝ)
            (2 * (N + 1)))
        (α : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) k)),
        (actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l m =
          (equivariantComplexGysinPushforward k N oD oW
            (Point.continuousMap (masterBlowupExceptionalι X I))
            h.analyticInclusion_equivariant
            (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) k (k + 2) k
              (by omega) (by omega))).hom α := by
  delta actualSliceFamily
  extract_lets
  dsimp only
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

/-- Positive-exponent formula for `actualSliceFamily`: for `l.val ≠ 0` the
exceptional slice class is the equivariant complex Gysin pushforward of the
explicit cup integrand (the `l`-th power of the stability lift of `pHat` cupped
with the pullback of the centre basis class along the actual projection). The
defining stage data and projection are retained as existential witnesses,
exactly as in `actualSliceFamily_snd_eq_equivariantPushforward`. -/
theorem actualSliceFamily_snd_eq_equivariantPushforward_pos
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
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I])))
    (q : ℕ) (l : Fin (r - 1)) (hl : l.val ≠ 0) (m : ιZ q) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
    let k := 2 * l.val + q
    ∃ (N : ℕ) (dT2 : T2Space (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (dCompact : CompactSpace (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (wT2 : T2Space (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
      (wCompact : CompactSpace (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
      (dReal : ChartedSpace (Fin (2 * N) → ℝ)
        (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (wReal : ChartedSpace (Fin (2 * (N + 1)) → ℝ)
        (borelApproximation (ComplexPoint W[X,I]) (k + 2))),
      letI := dT2
      letI := dCompact
      letI := wT2
      letI := wCompact
      letI := dReal
      letI := wReal
      ∃ (oD : TauCeti.HomologicalOrientation
            (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)) (Fin (2 * N) → ℝ) (2 * N))
        (oW : TauCeti.HomologicalOrientation
            (borelApproximation (ComplexPoint W[X,I]) (k + 2)) (Fin (2 * (N + 1)) → ℝ)
            (2 * (N + 1)))
        (πhatSch : D̂[X,I] ⟶ Z[X,I])
        (hπhatEv : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
          Point.continuousMap πhatSch (t • y) =
            t • Point.continuousMap πhatSch y)
        (hπhatId : πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
          masterBlowupExceptionalι X I ≫
            (masterBlowupBlowdown X I ≫ fst X Pline)),
        (actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l m =
          (equivariantComplexGysinPushforward k N oD oW
            (Point.continuousMap (masterBlowupExceptionalι X I))
            h.analyticInclusion_equivariant
            (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) k (k + 2) k
              (by omega) (by omega))).hom
            ((borelApproximation (ComplexPoint D̂[X,I]) k).singularCup ℂ
              (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl
              ((singularCohomologyCupPower
                (borelApproximation (ComplexPoint D̂[X,I]) k)
                ((LinearEquiv.ofBijective
                  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                    (M := ModuleCat.of ℂ ℂ)
                    (finiteModelInclusion (ComplexPoint D̂[X,I]) 2 k (by omega)) 2).hom
                  (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) 2 k 2
                    (by omega) (by decide))).symm h.pHat)).val l.val)
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ)
                (borelApproximationMap (Point.continuousMap πhatSch) hπhatEv k ≫
                  finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) k)
                q).hom (bZ q m))) := by
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
  let φhatS : W[X,I] ⟶ X ⊗ Pline := masterBlowupBlowdown X I
  let φS : W[X,I] ⟶ X := φhatS ≫ fst X Pline
  let jS : D̂[X,I] ⟶ W[X,I] := masterBlowupExceptionalι X I
  let iZS : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  let πSchemeS : (E[X,I]).subscheme ⟶ I.subscheme :=
    ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom ≫
      Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι ≫ g.centerIso.hom
  have centerOverS : g.centerIso.hom ≫ I.subschemeι =
      (C[X,I]).subschemeι ≫ (fst X Pline).left := by
    have he : (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
    simpa only [Category.assoc, he, Category.comp_id] using
      congrArg (fun u => u ≫ (fst X Pline).left) g.centerIso_over
  have projectionOverS : πSchemeS ≫ I.subschemeι = jS.left ≫ φS.left := by
    let e := ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom
    let sndC := Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let fstC := Limits.pullback.fst (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let p := (fst X Pline).left
    have hs : sndC ≫ g.centerIso.hom ≫ I.subschemeι =
        fstC ≫ (C[X,I]).blowUpπ ≫ p := by
      rw [centerOverS]
      dsimp only [sndC, fstC]
      rw [Limits.pullback.condition_assoc]
    have hassoc : πSchemeS ≫ I.subschemeι =
        e ≫ sndC ≫ g.centerIso.hom ≫ I.subschemeι := by
      change (e ≫ sndC ≫ g.centerIso.hom) ≫ I.subschemeι = _
      simp only [Category.assoc]
    rw [hassoc, hs, ← Category.assoc e fstC]
    have hef : e ≫ fstC = (E[X,I]).subschemeι :=
      (C[X,I]).comapIso_hom_fst (C[X,I]).blowUpπ
    rw [hef]
    change (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ p = jS.left ≫ φhatS.left ≫ p
    simp [jS, φhatS, masterBlowupExceptionalι_left, masterBlowupBlowdown_left]
  let πhatSch : D̂[X,I] ⟶ Z[X,I] := Over.homMk πSchemeS (by
    change πSchemeS ≫ I.subschemeι ≫ X.hom = (D̂[X,I]).hom
    rw [← Category.assoc, projectionOverS, Category.assoc, φS.w, jS.w])
  have hφS : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap φS (t • w) = t • Point.continuousMap φS w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map φS (t • w) = Point.map φS w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        φhatS ≫ fst X Pline = w ≫ φhatS ≫ fst X Pline
    have he : g.action.smul ≫ φhatS = ((T).X ◁ φhatS) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ fst X Pline =
        SemiCartesianMonoidalCategory.snd (T).X (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ φhatS) ≫ fst X Pline := by simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  have hiS : πhatSch ≫ iZS = jS ≫ φS := by
    apply Over.OverMorphism.ext
    exact projectionOverS
  have hπS : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
      Point.continuousMap πhatSch (t • y) = t • Point.continuousMap πhatSch y := by
    intro t y
    apply Over.OverMorphism.ext
    apply (cancel_mono I.subschemeι).1
    change ((Point.map πhatSch (t • y)) ≫ iZS).left =
      ((Point.map πhatSch y) ≫ iZS).left
    change (((t • y) ≫ πhatSch) ≫ iZS).left = ((y ≫ πhatSch) ≫ iZS).left
    simp only [Category.assoc, hiS]
    change (Point.continuousMap φS (Point.continuousMap jS (t • y))).left =
      (Point.continuousMap φS (Point.continuousMap jS y)).left
    rw [h.analyticInclusion_equivariant, hφS]
    rfl
  have hπhatIdS : πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
      masterBlowupExceptionalι X I ≫
        (masterBlowupBlowdown X I ≫ fst X Pline) := hiS
  delta actualSliceFamily
  extract_lets
  dsimp only
  exact ⟨_, _, _, _, _, _, _, _, _, πhatSch, hπS, hπhatIdS,
    congrArg _ (dif_neg hl)⟩

/-- Zero-exponent formula for `actualSliceFamily`: for `l.val = 0` the
exceptional slice class is the equivariant complex Gysin pushforward of the
plain pullback of the centre basis class along the actual projection (the
defining zero branch, transported from stage `q` to stage `k = 2 * l.val + q`).
The defining stage data and projection are retained as existential witnesses,
exactly as in `actualSliceFamily_snd_eq_equivariantPushforward_pos`. -/
theorem actualSliceFamily_snd_eq_equivariantPushforward_zero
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
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I])))
    (q : ℕ) (l : Fin (r - 1)) (hl : l.val = 0) (m : ιZ q) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
    let k := 2 * l.val + q
    ∃ (N : ℕ) (dT2 : T2Space (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (dCompact : CompactSpace (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (wT2 : T2Space (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
      (wCompact : CompactSpace (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
      (dReal : ChartedSpace (Fin (2 * N) → ℝ)
        (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (wReal : ChartedSpace (Fin (2 * (N + 1)) → ℝ)
        (borelApproximation (ComplexPoint W[X,I]) (k + 2))),
      letI := dT2
      letI := dCompact
      letI := wT2
      letI := wCompact
      letI := dReal
      letI := wReal
      ∃ (oD : TauCeti.HomologicalOrientation
            (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)) (Fin (2 * N) → ℝ) (2 * N))
        (oW : TauCeti.HomologicalOrientation
            (borelApproximation (ComplexPoint W[X,I]) (k + 2)) (Fin (2 * (N + 1)) → ℝ)
            (2 * (N + 1)))
        (πhatSch : D̂[X,I] ⟶ Z[X,I])
        (hπhatEv : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
          Point.continuousMap πhatSch (t • y) =
            t • Point.continuousMap πhatSch y)
        (hπhatId : πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
          masterBlowupExceptionalι X I ≫
            (masterBlowupBlowdown X I ≫ fst X Pline)),
        (actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l m =
          (equivariantComplexGysinPushforward k N oD oW
            (Point.continuousMap (masterBlowupExceptionalι X I))
            h.analyticInclusion_equivariant
            (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) k (k + 2) k
              (by omega) (by omega))).hom
            ((show q = k by show q = 2 * l.val + q; omega) ▸
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ)
                (borelApproximationMap (Point.continuousMap πhatSch) hπhatEv q ≫
                  finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) q)
                q).hom (bZ q m) :
                ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) q))) := by
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
  let φhatS : W[X,I] ⟶ X ⊗ Pline := masterBlowupBlowdown X I
  let φS : W[X,I] ⟶ X := φhatS ≫ fst X Pline
  let jS : D̂[X,I] ⟶ W[X,I] := masterBlowupExceptionalι X I
  let iZS : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  let πSchemeS : (E[X,I]).subscheme ⟶ I.subscheme :=
    ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom ≫
      Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι ≫ g.centerIso.hom
  have centerOverS : g.centerIso.hom ≫ I.subschemeι =
      (C[X,I]).subschemeι ≫ (fst X Pline).left := by
    have he : (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
    simpa only [Category.assoc, he, Category.comp_id] using
      congrArg (fun u => u ≫ (fst X Pline).left) g.centerIso_over
  have projectionOverS : πSchemeS ≫ I.subschemeι = jS.left ≫ φS.left := by
    let e := ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom
    let sndC := Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let fstC := Limits.pullback.fst (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let p := (fst X Pline).left
    have hs : sndC ≫ g.centerIso.hom ≫ I.subschemeι =
        fstC ≫ (C[X,I]).blowUpπ ≫ p := by
      rw [centerOverS]
      dsimp only [sndC, fstC]
      rw [Limits.pullback.condition_assoc]
    have hassoc : πSchemeS ≫ I.subschemeι =
        e ≫ sndC ≫ g.centerIso.hom ≫ I.subschemeι := by
      change (e ≫ sndC ≫ g.centerIso.hom) ≫ I.subschemeι = _
      simp only [Category.assoc]
    rw [hassoc, hs, ← Category.assoc e fstC]
    have hef : e ≫ fstC = (E[X,I]).subschemeι :=
      (C[X,I]).comapIso_hom_fst (C[X,I]).blowUpπ
    rw [hef]
    change (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ p = jS.left ≫ φhatS.left ≫ p
    simp [jS, φhatS, masterBlowupExceptionalι_left, masterBlowupBlowdown_left]
  let πhatSch : D̂[X,I] ⟶ Z[X,I] := Over.homMk πSchemeS (by
    change πSchemeS ≫ I.subschemeι ≫ X.hom = (D̂[X,I]).hom
    rw [← Category.assoc, projectionOverS, Category.assoc, φS.w, jS.w])
  have hφS : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap φS (t • w) = t • Point.continuousMap φS w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map φS (t • w) = Point.map φS w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        φhatS ≫ fst X Pline = w ≫ φhatS ≫ fst X Pline
    have he : g.action.smul ≫ φhatS = ((T).X ◁ φhatS) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ fst X Pline =
        SemiCartesianMonoidalCategory.snd (T).X (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ φhatS) ≫ fst X Pline := by simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  have hiS : πhatSch ≫ iZS = jS ≫ φS := by
    apply Over.OverMorphism.ext
    exact projectionOverS
  have hπS : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
      Point.continuousMap πhatSch (t • y) = t • Point.continuousMap πhatSch y := by
    intro t y
    apply Over.OverMorphism.ext
    apply (cancel_mono I.subschemeι).1
    change ((Point.map πhatSch (t • y)) ≫ iZS).left =
      ((Point.map πhatSch y) ≫ iZS).left
    change (((t • y) ≫ πhatSch) ≫ iZS).left = ((y ≫ πhatSch) ≫ iZS).left
    simp only [Category.assoc, hiS]
    change (Point.continuousMap φS (Point.continuousMap jS (t • y))).left =
      (Point.continuousMap φS (Point.continuousMap jS y)).left
    rw [h.analyticInclusion_equivariant, hφS]
    rfl
  have hπhatIdS : πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
      masterBlowupExceptionalι X I ≫
        (masterBlowupBlowdown X I ≫ fst X Pline) := hiS
  delta actualSliceFamily
  extract_lets
  dsimp only
  exact ⟨_, _, _, _, _, _, _, _, _, πhatSch, hπS, hπhatIdS,
    congrArg _ (dif_pos hl)⟩

/-- Normalized zero-exponent formula for `actualSliceFamily`: for `l.val = 0`
the exceptional slice class is the equivariant complex Gysin pushforward of the
plain pullback of the centre basis class, but with the actual normalized stage
choices retained: complex charts on the stage `k + 2` Borel models for which
both models are complex analytic manifolds, the Borel approximation of the
exceptional inclusion is a closed embedding and an immersion, and every
homogeneous-coordinate affine trivialization is a local biholomorphism, and
with the real charts and homological orientations in the pushforward chosen
from those same complex charts by `complexChartTauOrientation`. This is the
zero-exponent analogue of the stage data in
`degenerationBorelStageGeometryData_spec`, with the Betti push at stage `k + 2`
on these same charts obtained by unfolding
`equivariantComplexGysinPushforward` as in
`actualSliceFamily_snd_pullback_eq_zero_of_disjoint`. -/
theorem actualSliceFamily_snd_eq_equivariantPushforward_zero_normalized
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
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I])))
    (q : ℕ) (l : Fin (r - 1)) (hl : l.val = 0) (m : ιZ q) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
    let k := 2 * l.val + q
    ∃ (n : ℕ) (hd : SmoothOfRelativeDimension n (D̂[X,I]).hom)
      (hw : SmoothOfRelativeDimension (n + 1) (W[X,I]).hom),
      letI := hd
      letI := hw
      ∃ (dT2 : T2Space (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (dCompact : CompactSpace (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (wT2 : T2Space (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
      (wCompact : CompactSpace (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
      (cD : ChartedSpace (Fin (n + (k + 2)) → ℂ)
        (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (cW : ChartedSpace (Fin (n + (k + 2) + 1) → ℂ)
        (borelApproximation (ComplexPoint W[X,I]) (k + 2))),
      letI := dT2
      letI := dCompact
      letI := wT2
      letI := wCompact
      letI := cD
      letI := cW
      ∃ (hManD : IsManifold 𝓘(ℂ, Fin (n + (k + 2)) → ℂ) ω
          (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
        (hManW : IsManifold 𝓘(ℂ, Fin (n + (k + 2) + 1) → ℂ) ω
          (borelApproximation (ComplexPoint W[X,I]) (k + 2))),
        letI := hManD
        letI := hManW
        ∃ (πhatSch : D̂[X,I] ⟶ Z[X,I])
          (hπhatEv : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
            Point.continuousMap πhatSch (t • y) =
              t • Point.continuousMap πhatSch y)
          (hπhatId : πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
            masterBlowupExceptionalι X I ≫
              (masterBlowupBlowdown X I ≫ fst X Pline)),
          letI := (complexChartTauOrientation (n + (k + 2))
            (borelApproximation (ComplexPoint D̂[X,I]) (k + 2))).choose
          letI := (complexChartTauOrientation (n + (k + 2) + 1)
            (borelApproximation (ComplexPoint W[X,I]) (k + 2))).choose
          (Topology.IsClosedEmbedding
            (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
              h.analyticInclusion_equivariant (k + 2))) ∧
          (Manifold.IsImmersion 𝓘(ℂ, Fin (n + (k + 2)) → ℂ)
            𝓘(ℂ, Fin (n + (k + 2) + 1) → ℂ) ω
            (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
              h.analyticInclusion_equivariant (k + 2))) ∧
          (∀ i : Fin ((k + 2) + 1),
            IsLocalDiffeomorph (N := borelApproximation (ComplexPoint D̂[X,I]) (k + 2))
              (𝓘(ℂ, Fin (k + 2) → ℂ).prod 𝓘(ℂ, Fin n → ℂ))
              𝓘(ℂ, Fin (n + (k + 2)) → ℂ) ω
              (affineSection (ComplexPoint D̂[X,I]) (k + 2) i) ∧
            IsLocalDiffeomorph (N := borelApproximation (ComplexPoint W[X,I]) (k + 2))
              (𝓘(ℂ, Fin (k + 2) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
              𝓘(ℂ, Fin (n + (k + 2) + 1) → ℂ) ω
              (affineSection (ComplexPoint W[X,I]) (k + 2) i)) ∧
          (actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l m =
            (equivariantComplexGysinPushforward k (n + (k + 2))
              (complexChartTauOrientation (n + (k + 2)) _).choose_spec.choose
              (complexChartTauOrientation (n + (k + 2) + 1) _).choose_spec.choose
              (Point.continuousMap (masterBlowupExceptionalι X I))
              h.analyticInclusion_equivariant
              (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) k (k + 2) k
                (by omega) (by omega))).hom
              ((show q = k by show q = 2 * l.val + q; omega) ▸
                ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                  (M := ModuleCat.of ℂ ℂ)
                  (borelApproximationMap (Point.continuousMap πhatSch) hπhatEv q ≫
                    finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) q)
                  q).hom (bZ q m) :
                  ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) q))) ∧
          (actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l m =
            bettiOrientedGysinPushforward ℂ (2 * (n + (k + 2)))
              (2 * ((n + (k + 2)) + 1))
              (borelApproximation (ComplexPoint D̂[X,I]) (k + 2))
              (borelApproximation (ComplexPoint W[X,I]) (k + 2))
              (complexChartTauOrientation (n + (k + 2)) _).choose_spec.choose
              (complexChartTauOrientation (n + (k + 2) + 1) _).choose_spec.choose
              (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
                h.analyticInclusion_equivariant (k + 2)) k (k + 2) (by omega)
              ((LinearEquiv.ofBijective
                ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
                    (ModuleCat.of ℂ ℂ) k).map
                  (finiteModelInclusion (ComplexPoint D̂[X,I]) k (k + 2)
                    (by omega)).op).hom
                (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) k (k + 2) k
                  (by omega) (by omega))).symm
                ((show q = k by show q = 2 * l.val + q; omega) ▸
                  ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                    (M := ModuleCat.of ℂ ℂ)
                    (borelApproximationMap (Point.continuousMap πhatSch) hπhatEv q ≫
                      finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) q)
                    q).hom (bZ q m) :
                    ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) q)))) := by
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
  let φhatS : W[X,I] ⟶ X ⊗ Pline := masterBlowupBlowdown X I
  let φS : W[X,I] ⟶ X := φhatS ≫ fst X Pline
  let jS : D̂[X,I] ⟶ W[X,I] := masterBlowupExceptionalι X I
  let iZS : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  let πSchemeS : (E[X,I]).subscheme ⟶ I.subscheme :=
    ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom ≫
      Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι ≫ g.centerIso.hom
  have centerOverS : g.centerIso.hom ≫ I.subschemeι =
      (C[X,I]).subschemeι ≫ (fst X Pline).left := by
    have he : (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
    simpa only [Category.assoc, he, Category.comp_id] using
      congrArg (fun u => u ≫ (fst X Pline).left) g.centerIso_over
  have projectionOverS : πSchemeS ≫ I.subschemeι = jS.left ≫ φS.left := by
    let e := ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom
    let sndC := Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let fstC := Limits.pullback.fst (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let p := (fst X Pline).left
    have hs : sndC ≫ g.centerIso.hom ≫ I.subschemeι =
        fstC ≫ (C[X,I]).blowUpπ ≫ p := by
      rw [centerOverS]
      dsimp only [sndC, fstC]
      rw [Limits.pullback.condition_assoc]
    have hassoc : πSchemeS ≫ I.subschemeι =
        e ≫ sndC ≫ g.centerIso.hom ≫ I.subschemeι := by
      change (e ≫ sndC ≫ g.centerIso.hom) ≫ I.subschemeι = _
      simp only [Category.assoc]
    rw [hassoc, hs, ← Category.assoc e fstC]
    have hef : e ≫ fstC = (E[X,I]).subschemeι :=
      (C[X,I]).comapIso_hom_fst (C[X,I]).blowUpπ
    rw [hef]
    change (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ p = jS.left ≫ φhatS.left ≫ p
    simp [jS, φhatS, masterBlowupExceptionalι_left, masterBlowupBlowdown_left]
  let πhatSch : D̂[X,I] ⟶ Z[X,I] := Over.homMk πSchemeS (by
    change πSchemeS ≫ I.subschemeι ≫ X.hom = (D̂[X,I]).hom
    rw [← Category.assoc, projectionOverS, Category.assoc, φS.w, jS.w])
  have hφS : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap φS (t • w) = t • Point.continuousMap φS w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map φS (t • w) = Point.map φS w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        φhatS ≫ fst X Pline = w ≫ φhatS ≫ fst X Pline
    have he : g.action.smul ≫ φhatS = ((T).X ◁ φhatS) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ fst X Pline =
        SemiCartesianMonoidalCategory.snd (T).X (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ φhatS) ≫ fst X Pline := by simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  have hiS : πhatSch ≫ iZS = jS ≫ φS := by
    apply Over.OverMorphism.ext
    exact projectionOverS
  have hπS : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
      Point.continuousMap πhatSch (t • y) = t • Point.continuousMap πhatSch y := by
    intro t y
    apply Over.OverMorphism.ext
    apply (cancel_mono I.subschemeι).1
    change ((Point.map πhatSch (t • y)) ≫ iZS).left =
      ((Point.map πhatSch y) ≫ iZS).left
    change (((t • y) ≫ πhatSch) ≫ iZS).left = ((y ≫ πhatSch) ≫ iZS).left
    simp only [Category.assoc, hiS]
    change (Point.continuousMap φS (Point.continuousMap jS (t • y))).left =
      (Point.continuousMap φS (Point.continuousMap jS y)).left
    rw [h.analyticInclusion_equivariant, hφS]
    rfl
  have hπhatIdS : πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
      masterBlowupExceptionalι X I ≫
        (masterBlowupBlowdown X I ≫ fst X Pline) := hiS
  let hex := degenerationBorelStageComplexGeometry X hX I r hr hcodim g h
  let stage := hex.choose_spec.choose_spec.choose_spec (2 * l.val + q + 2)
  let hgeo := stage.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  delta actualSliceFamily
  extract_lets
  dsimp only
  letI := stage.choose
  letI := stage.choose_spec.choose
  letI := stage.choose_spec.choose_spec.choose
  letI := stage.choose_spec.choose_spec.choose_spec.choose
  letI := stage.choose_spec.choose_spec.choose_spec.choose_spec.choose
  letI := stage.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  letI := hgeo.1
  letI := hgeo.2.1
  letI := (complexChartTauOrientation (hex.choose + (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2))).choose
  letI := (complexChartTauOrientation (hex.choose + (2 * l.val + q + 2) + 1)
    (borelApproximation (ComplexPoint W[X,I]) (2 * l.val + q + 2))).choose
  exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
    stage.choose, stage.choose_spec.choose, stage.choose_spec.choose_spec.choose,
    stage.choose_spec.choose_spec.choose_spec.choose,
    stage.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    stage.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    hgeo.1, hgeo.2.1, πhatSch, hπS, hπhatIdS,
    hgeo.2.2.1, hgeo.2.2.2.1, hgeo.2.2.2.2,
    congrArg _ (dif_pos hl),
    (congrArg _ (dif_pos hl)).trans
      (equivariantComplexGysinPushforward_apply _ _ _ _ _ _ _ _)⟩


/- Positive-exponent stage formula for `actualSliceFamily`, retaining the normalized complex chart data and the explicit stage-`k` exceptional integrand. -/
theorem actualSliceFamily_snd_eq_equivariantPushforward_pos_normalized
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
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I])))
    (q : ℕ) (l : Fin (r - 1)) (hl : l.val ≠ 0) (m : ιZ q) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
    let k := 2 * l.val + q
    ∃ (n : ℕ) (hd : SmoothOfRelativeDimension n (D̂[X,I]).hom)
      (hw : SmoothOfRelativeDimension (n + 1) (W[X,I]).hom),
      letI := hd
      letI := hw
      ∃ (dT2 : T2Space (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (dCompact : CompactSpace (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (wT2 : T2Space (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
      (wCompact : CompactSpace (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
      (cD : ChartedSpace (Fin (n + (k + 2)) → ℂ)
        (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (cW : ChartedSpace (Fin (n + (k + 2) + 1) → ℂ)
        (borelApproximation (ComplexPoint W[X,I]) (k + 2))),
      letI := dT2
      letI := dCompact
      letI := wT2
      letI := wCompact
      letI := cD
      letI := cW
      ∃ (hManD : IsManifold 𝓘(ℂ, Fin (n + (k + 2)) → ℂ) ω
          (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
        (hManW : IsManifold 𝓘(ℂ, Fin (n + (k + 2) + 1) → ℂ) ω
          (borelApproximation (ComplexPoint W[X,I]) (k + 2))),
        letI := hManD
        letI := hManW
        ∃ (πhatSch : D̂[X,I] ⟶ Z[X,I])
          (hπhatEv : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
            Point.continuousMap πhatSch (t • y) =
              t • Point.continuousMap πhatSch y)
          (hπhatId : πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
            masterBlowupExceptionalι X I ≫
              (masterBlowupBlowdown X I ≫ fst X Pline)),
          letI := (complexChartTauOrientation (n + (k + 2))
            (borelApproximation (ComplexPoint D̂[X,I]) (k + 2))).choose
          letI := (complexChartTauOrientation (n + (k + 2) + 1)
            (borelApproximation (ComplexPoint W[X,I]) (k + 2))).choose
          (Topology.IsClosedEmbedding
            (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
              h.analyticInclusion_equivariant (k + 2))) ∧
          (Manifold.IsImmersion 𝓘(ℂ, Fin (n + (k + 2)) → ℂ)
            𝓘(ℂ, Fin (n + (k + 2) + 1) → ℂ) ω
            (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
              h.analyticInclusion_equivariant (k + 2))) ∧
          (∀ i : Fin ((k + 2) + 1),
            IsLocalDiffeomorph (N := borelApproximation (ComplexPoint D̂[X,I]) (k + 2))
              (𝓘(ℂ, Fin (k + 2) → ℂ).prod 𝓘(ℂ, Fin n → ℂ))
              𝓘(ℂ, Fin (n + (k + 2)) → ℂ) ω
              (affineSection (ComplexPoint D̂[X,I]) (k + 2) i) ∧
            IsLocalDiffeomorph (N := borelApproximation (ComplexPoint W[X,I]) (k + 2))
              (𝓘(ℂ, Fin (k + 2) → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
              𝓘(ℂ, Fin (n + (k + 2) + 1) → ℂ) ω
              (affineSection (ComplexPoint W[X,I]) (k + 2) i)) ∧
          (actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l m =
            bettiOrientedGysinPushforward ℂ (2 * (n + (k + 2)))
              (2 * ((n + (k + 2)) + 1))
              (borelApproximation (ComplexPoint D̂[X,I]) (k + 2))
              (borelApproximation (ComplexPoint W[X,I]) (k + 2))
              (complexChartTauOrientation (n + (k + 2)) _).choose_spec.choose
              (complexChartTauOrientation (n + (k + 2) + 1) _).choose_spec.choose
              (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
                h.analyticInclusion_equivariant (k + 2)) k (k + 2) (by omega)
              ((LinearEquiv.ofBijective
                ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
                    (ModuleCat.of ℂ ℂ) k).map
                  (finiteModelInclusion (ComplexPoint D̂[X,I]) k (k + 2)
                    (by omega)).op).hom
                (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) k (k + 2) k
                  (by omega) (by omega))).symm
                ((borelApproximation (ComplexPoint D̂[X,I]) k).singularCup ℂ
                  (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl
                  ((singularCohomologyCupPower
                    (borelApproximation (ComplexPoint D̂[X,I]) k)
                    ((LinearEquiv.ofBijective
                      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                        (M := ModuleCat.of ℂ ℂ)
                        (finiteModelInclusion (ComplexPoint D̂[X,I]) 2 k (by omega)) 2).hom
                      (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) 2 k 2
                        (by omega) (by decide))).symm h.pHat)).val l.val)
                  ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                    (M := ModuleCat.of ℂ ℂ)
                    (borelApproximationMap (Point.continuousMap πhatSch) hπhatEv k ≫
                      finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) k)
                    q).hom (bZ q m)))) := by
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
  let φhatS : W[X,I] ⟶ X ⊗ Pline := masterBlowupBlowdown X I
  let φS : W[X,I] ⟶ X := φhatS ≫ fst X Pline
  let jS : D̂[X,I] ⟶ W[X,I] := masterBlowupExceptionalι X I
  let iZS : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  let πSchemeS : (E[X,I]).subscheme ⟶ I.subscheme :=
    ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom ≫
      Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι ≫ g.centerIso.hom
  have centerOverS : g.centerIso.hom ≫ I.subschemeι =
      (C[X,I]).subschemeι ≫ (fst X Pline).left := by
    have he : (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
    simpa only [Category.assoc, he, Category.comp_id] using
      congrArg (fun u => u ≫ (fst X Pline).left) g.centerIso_over
  have projectionOverS : πSchemeS ≫ I.subschemeι = jS.left ≫ φS.left := by
    let e := ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom
    let sndC := Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let fstC := Limits.pullback.fst (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let p := (fst X Pline).left
    have hs : sndC ≫ g.centerIso.hom ≫ I.subschemeι =
        fstC ≫ (C[X,I]).blowUpπ ≫ p := by
      rw [centerOverS]
      dsimp only [sndC, fstC]
      rw [Limits.pullback.condition_assoc]
    have hassoc : πSchemeS ≫ I.subschemeι =
        e ≫ sndC ≫ g.centerIso.hom ≫ I.subschemeι := by
      change (e ≫ sndC ≫ g.centerIso.hom) ≫ I.subschemeι = _
      simp only [Category.assoc]
    rw [hassoc, hs, ← Category.assoc e fstC]
    have hef : e ≫ fstC = (E[X,I]).subschemeι :=
      (C[X,I]).comapIso_hom_fst (C[X,I]).blowUpπ
    rw [hef]
    change (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ p = jS.left ≫ φhatS.left ≫ p
    simp [jS, φhatS, masterBlowupExceptionalι_left, masterBlowupBlowdown_left]
  let πhatSch : D̂[X,I] ⟶ Z[X,I] := Over.homMk πSchemeS (by
    change πSchemeS ≫ I.subschemeι ≫ X.hom = (D̂[X,I]).hom
    rw [← Category.assoc, projectionOverS, Category.assoc, φS.w, jS.w])
  have hφS : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap φS (t • w) = t • Point.continuousMap φS w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map φS (t • w) = Point.map φS w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        φhatS ≫ fst X Pline = w ≫ φhatS ≫ fst X Pline
    have he : g.action.smul ≫ φhatS = ((T).X ◁ φhatS) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ fst X Pline =
        SemiCartesianMonoidalCategory.snd (T).X (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ φhatS) ≫ fst X Pline := by simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  have hiS : πhatSch ≫ iZS = jS ≫ φS := by
    apply Over.OverMorphism.ext
    exact projectionOverS
  have hπS : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
      Point.continuousMap πhatSch (t • y) = t • Point.continuousMap πhatSch y := by
    intro t y
    apply Over.OverMorphism.ext
    apply (cancel_mono I.subschemeι).1
    change ((Point.map πhatSch (t • y)) ≫ iZS).left =
      ((Point.map πhatSch y) ≫ iZS).left
    change (((t • y) ≫ πhatSch) ≫ iZS).left = ((y ≫ πhatSch) ≫ iZS).left
    simp only [Category.assoc, hiS]
    change (Point.continuousMap φS (Point.continuousMap jS (t • y))).left =
      (Point.continuousMap φS (Point.continuousMap jS y)).left
    rw [h.analyticInclusion_equivariant, hφS]
    rfl
  have hπhatIdS : πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
      masterBlowupExceptionalι X I ≫
        (masterBlowupBlowdown X I ≫ fst X Pline) := hiS
  let hex := degenerationBorelStageComplexGeometry X hX I r hr hcodim g h
  let stage := hex.choose_spec.choose_spec.choose_spec (2 * l.val + q + 2)
  let hgeo := stage.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  delta actualSliceFamily
  extract_lets
  dsimp only
  letI := stage.choose
  letI := stage.choose_spec.choose
  letI := stage.choose_spec.choose_spec.choose
  letI := stage.choose_spec.choose_spec.choose_spec.choose
  letI := stage.choose_spec.choose_spec.choose_spec.choose_spec.choose
  letI := stage.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  letI := hgeo.1
  letI := hgeo.2.1
  letI := (complexChartTauOrientation (hex.choose + (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2))).choose
  letI := (complexChartTauOrientation (hex.choose + (2 * l.val + q + 2) + 1)
    (borelApproximation (ComplexPoint W[X,I]) (2 * l.val + q + 2))).choose
  exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
    stage.choose, stage.choose_spec.choose, stage.choose_spec.choose_spec.choose,
    stage.choose_spec.choose_spec.choose_spec.choose,
    stage.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    stage.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    hgeo.1, hgeo.2.1, πhatSch, hπS, hπhatIdS,
    hgeo.2.2.1, hgeo.2.2.2.1, hgeo.2.2.2.2,
    (congrArg _ (dif_neg hl)).trans
      (equivariantComplexGysinPushforward_apply _ _ _ _ _ _ _ _)⟩

/-- Pulling back an exceptional slice class of `actualSliceFamily` along a continuous
equivariant map whose image is disjoint from the exceptional divisor (and whose finite
Borel stage maps have closed range) gives zero: every exceptional slice class is a
Gysin pushforward along the exceptional inclusion, and such a pushforward pulls back
to zero along a disjoint map. -/
theorem actualSliceFamily_snd_pullback_eq_zero_of_disjoint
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
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I])))
    {B : Type} [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    (gB : C(B, ComplexPoint W[X,I]))
    (hdisj : Disjoint (Set.range (Point.continuousMap (masterBlowupExceptionalι X I)))
      (Set.range gB)) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    ∀ (hgB : ∀ (t : ℂˣ) (b : B), gB (t • b) = t • gB b)
      (hclosed : ∀ s, IsClosed (Set.range (borelApproximationMap gB hgB s)))
      (q : ℕ) (l : Fin (r - 1)) (m : ιZ q),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelApproximationMap gB hgB (2 * l.val + q + 2))
        (2 * l.val + q + 2)).hom
        ((actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l m) = 0 := by
  intro hgB hclosed q l m
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  let k := 2 * l.val + q
  obtain ⟨N, dT2, dCompact, wT2, wCompact, dReal, wReal, oD, oW, α, hcZ⟩ :=
    actualSliceFamily_snd_eq_equivariantPushforward X hX I r hr hcodim g h bX bZ hUnitX
      hUnitZ q l m
  letI := dT2
  letI := dCompact
  letI := wT2
  letI := wCompact
  letI := dReal
  letI := wReal
  have hManifold :
      ∀ (nD nY : ℕ) (MD MY MB : Type)
        [TopologicalSpace MD] [T2Space MD] [ChartedSpace (Fin nD → ℝ) MD] [CompactSpace MD]
        [TopologicalSpace MY] [T2Space MY] [ChartedSpace (Fin nY → ℝ) MY] [CompactSpace MY]
        [TopologicalSpace MB]
        (oD : TauCeti.HomologicalOrientation MD (Fin nD → ℝ) nD)
        (oY : TauCeti.HomologicalOrientation MY (Fin nY → ℝ) nY)
        (f' : TopCat.of MD ⟶ TopCat.of MY) (g' : TopCat.of MB ⟶ TopCat.of MY)
        (hnx : nY = nD + 2)
        (_hdisj' : Disjoint (Set.range f') (Set.range g'))
        (_hclosed' : IsClosed (Set.range g'))
        (k : ℕ) (a' : (TopCat.of MD).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k),
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) g' (k + 2)).hom
          (bettiOrientedGysinPushforward ℂ nD nY MD MY oD oY f' k (k + 2) (by omega) a') = 0 := by
    intro nD nY MD MY MB _ _ _ _ _ _ _ _ _ oD oY f' g' hnx hdisj' hclosed' k a'
    by_cases hkm : k ≤ nD
    · set β := bettiOrientedGysinPushforward ℂ nD nY MD MY oD oY f' k (k + 2) (by omega) a'
      have hcap := bettiDivisorGysin_cap nD nY MD MY oD oY f' hnx k hkm a'
      set V : TopologicalSpace.Opens MY := ⟨(Set.range g')ᶜ, hclosed'.isOpen_compl⟩
      have hsubV : Set.range f' ⊆ (V : Set MY) := Set.subset_compl_iff_disjoint_right.2 hdisj'
      let fV : TopCat.of MD ⟶ TopCat.of V :=
        TopCat.ofHom ⟨fun x => ⟨f' x, hsubV ⟨x, rfl⟩⟩, f'.hom.continuous.subtype_mk _⟩
      let iV : TopCat.of V ⟶ TopCat.of MY := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
      have hfac : fV ≫ iV = f' := by ext x; rfl
      let L : ModuleCat.{0} ℤ := (ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (𝟙_ (ModuleCat ℂ))
      let resC := (TopCat.of MY).restrictScalarsCohomologyMap
        (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) (k + 2)
      let resHY := (TopCat.of MY).restrictScalarsHomologyMap (Int.castRingHom ℂ) (𝟙 _) (nD - k)
      let resHV := (TopCat.of V).restrictScalarsHomologyMap (Int.castRingHom ℂ) (𝟙 _) (nD - k)
      have hvanMod :
          ∀ (_ : Linear ℤ (ModuleCat.{0} ℤ)) [MonoidalLinear ℤ (ModuleCat.{0} ℤ)],
          ∀ (βZ : (TopCat.of MY).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L (k + 2)),
            (((TopCat.of MY).singularCap ℤ (ρ_ _).inv (ρ_ L).hom
                (k + 2) (nD - k) nY (by omega) βZ).hom
              (oY.fundamentalClass (Module.finrank_fin_fun ℝ))) ∈
              Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) (nD - k)).obj L).map iV).hom →
            (TopCat.singularCohomologyMap g' (k + 2)).hom βZ = 0 := by
        intro hLin _ βZ hmem
        obtain rfl := Subsingleton.elim hLin Linear.preadditiveIntLinear
        let : Linear ℤ (ModuleCat.{0} ℤ) := Linear.preadditiveIntLinear
        have hcapEq := TopCat.singularCapAddHom_apply ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
          (ρ_ L).hom (TopCat.of MY) (show (k + 2) + (nD - k) = nY by omega)
          (oY.fundamentalClass (Module.finrank_fin_fun ℝ)) βZ
        have hmem' :
            (TopCat.of MY).singularCapAddHom ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ L).hom
                (show (k + 2) + (nD - k) = nY by omega)
                (oY.fundamentalClass (Module.finrank_fin_fun ℝ)) βZ ∈
              Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) (nD - k)).obj L).map iV).hom :=
          hcapEq.symm ▸ hmem
        exact oY.singularCohomologyMap_eq_zero_of_singularCapAddHom_mem_range
          (Module.finrank_fin_fun ℝ) L (show (k + 2) + (nD - k) = nY by omega)
          V βZ hmem' g' (by exact disjoint_compl_right)
      have hvan : (TopCat.singularCohomologyMap g' (k + 2)).hom (resC.hom β) = 0 := by
        refine hvanMod ModuleCat.instLinear (resC.hom β) ?_
        let yVℂ := AlgebraicTopology.Singular.homologyMap ℂ (nD - k) fV
          ((complexCoefficientCap (TopCat.of MD) k (nD - k) nD (Nat.add_sub_cancel' hkm) a').hom
            (coefficientFundamentalClass ℂ nD MD oD))
        obtain ⟨yV, hyV⟩ := (ConcreteCategory.bijective_of_isIso resHV).2 yVℂ
        refine ⟨yV, ?_⟩
        apply (ConcreteCategory.bijective_of_isIso resHY).1
        have hnat := ConcreteCategory.congr_hom
          (TopCat.restrictScalarsHomologyMap_naturality (Int.castRingHom ℂ) (𝟙 _) iV (nD - k)) yV
        have hcomp := ConcreteCategory.congr_hom
          ((TopCat.of MY).restrictScalarsHomologyMap_comp_map_singularCap
            (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
            (k + 2) (nD - k) nY (by omega) β)
          (oY.fundamentalClass (Module.finrank_fin_fun ℝ))
        have hL : resHY.hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (nD - k)).obj L).map iV).hom yV) =
            AlgebraicTopology.Singular.homologyMap ℂ (nD - k) iV yVℂ := by
          have h1 := hnat
          dsimp only [resHY, resHV, L] at h1 ⊢
          exact h1.trans (congrArg _ hyV)
        have hR : resHY.hom (((TopCat.of MY).singularCap ℤ (ρ_ _).inv (ρ_ L).hom
              (k + 2) (nD - k) nY (by omega) (resC.hom β)).hom
            (oY.fundamentalClass (Module.finrank_fin_fun ℝ))) =
            (complexCoefficientCap (TopCat.of MY) (k + 2) (nD - k) nY (by omega) β).hom
              (coefficientFundamentalClass ℂ nY MY oY) := by
          have hfco : coefficientFundamentalClass ℂ nY MY oY =
              oY.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℂ := rfl
          rw [hfco, TauCeti.HomologicalOrientation.fundamentalClassOver_def]
          have hcomp' := hcomp.symm
          dsimp only [complexCoefficientCap, resC, resHY, L] at hcomp' ⊢
          exact hcomp'
        change resHY.hom _ = resHY.hom _
        rw [hL, hR, ← hcap, ← hfac]
        change (((singularHomologyFunctor (ModuleCat ℂ) (nD - k)).obj (ModuleCat.of ℂ ℂ)).map iV).hom
            ((((singularHomologyFunctor (ModuleCat ℂ) (nD - k)).obj (ModuleCat.of ℂ ℂ)).map fV).hom _) =
          (((singularHomologyFunctor (ModuleCat ℂ) (nD - k)).obj (ModuleCat.of ℂ ℂ)).map (fV ≫ iV)).hom _
        rw [Functor.map_comp]
        rfl
      have hnatC := ConcreteCategory.congr_hom
        (TopCat.restrictScalarsCohomologyMap_naturality (Int.castRingHom ℂ)
          (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) g' (k + 2)) β
      have hzeroC :
          ((TopCat.of MB).restrictScalarsCohomologyMap
            (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) (k + 2)).hom
            ((TopCat.singularCohomologyMap g' (k + 2)).hom β) = 0 :=
        hnatC.trans hvan
      have hinj := (ConcreteCategory.bijective_of_isIso
        ((TopCat.of MB).restrictScalarsCohomologyMap
          (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) (k + 2))).1
      exact hinj (hzeroC.trans (map_zero _).symm)
    · have h0 := bettiDivisorGysin_eq_zero nD nY MD MY oD oY f' hnx k (Nat.lt_of_not_ge hkm)
      rw [h0]
      simp
  have hdisjStage : Disjoint
      (Set.range (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant (k + 2)))
      (Set.range (borelApproximationMap gB hgB (k + 2))) := by
    rw [Set.disjoint_left]
    rintro y ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
    refine Quotient.inductionOn x₁ (fun ⟨e₁, u₁⟩ => ?_) hx₂
    refine Quotient.inductionOn x₂ (fun ⟨e₂, u₂⟩ => ?_)
    intro heq
    rw [borelApproximationMap_mk, borelApproximationMap_mk] at heq
    rcases Quotient.exact heq with ⟨t, ht⟩
    have h2 : t • (Point.continuousMap (masterBlowupExceptionalι X I)) u₁ = gB u₂ :=
      congrArg Prod.snd ht
    rw [← h.analyticInclusion_equivariant] at h2
    exact Set.disjoint_left.1 hdisj ⟨t • u₁, rfl⟩ ⟨u₂, h2.symm⟩
  rw [hcZ]
  simp only [equivariantComplexGysinPushforward_apply]
  change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (borelApproximationMap gB hgB (k + 2)) (k + 2)).hom
    (bettiOrientedGysinPushforward ℂ (2 * N) (2 * (N + 1))
      (borelApproximation (ComplexPoint D̂[X,I]) (k + 2))
      (borelApproximation (ComplexPoint W[X,I]) (k + 2)) oD oW
      (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant (k + 2)) k (k + 2) (by omega) _) = 0
  exact hManifold _ _ _ _ _ oD oW _ _ (by omega) hdisjStage (hclosed (k + 2)) k _

/-- Defining stage data of a zero-exponent exceptional slice class: the class is the
equivariant pushforward of a class equal (across `2 * 0 + q = q`) to the pullback of the
centre basis class along the defining projection, at the defining stage with the
complex-chart orientations, and for those data the pullback along the stage exceptional
inclusion of the pushforward of the unit class is minus the stable stage representative
of `p̂`. -/
private theorem actualSliceFamily_snd_stageData_zero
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
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I])))
    (q : ℕ) (l : Fin (r - 1)) (hl : l.val = 0) (m : ιZ q) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
    let k := 2 * l.val + q
    ∃ (πhatSch : D̂[X,I] ⟶ Z[X,I])
        (hπhatEv : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
          Point.continuousMap πhatSch (t • y) =
            t • Point.continuousMap πhatSch y)
        (_hπhatId : πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
          masterBlowupExceptionalι X I ≫
            (masterBlowupBlowdown X I ≫ fst X Pline))
      (N : ℕ) (dT2 : T2Space (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (dCompact : CompactSpace (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (wT2 : T2Space (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
      (wCompact : CompactSpace (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
      (dReal : ChartedSpace (Fin (2 * N) → ℝ)
        (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
      (wReal : ChartedSpace (Fin (2 * (N + 1)) → ℝ)
        (borelApproximation (ComplexPoint W[X,I]) (k + 2))),
      letI := dT2
      letI := dCompact
      letI := wT2
      letI := wCompact
      letI := dReal
      letI := wReal
      ∃ (oD : TauCeti.HomologicalOrientation
            (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)) (Fin (2 * N) → ℝ) (2 * N))
        (oW : TauCeti.HomologicalOrientation
            (borelApproximation (ComplexPoint W[X,I]) (k + 2)) (Fin (2 * (N + 1)) → ℝ)
            (2 * (N + 1)))
        (α : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) k)),
      (k ≤ 2 * N) ∧
      Topology.IsClosedEmbedding
        (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
          h.analyticInclusion_equivariant (k + 2)) ∧
      (actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l m =
        (equivariantComplexGysinPushforward k N oD oW
          (Point.continuousMap (masterBlowupExceptionalι X I))
          h.analyticInclusion_equivariant
          (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) k (k + 2) k
            (by omega) (by omega))).hom α ∧
      HEq α ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (borelApproximationMap (Point.continuousMap πhatSch) hπhatEv q ≫
            finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) q) q).hom (bZ q m)) ∧
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
            h.analyticInclusion_equivariant (k + 2)) 2).hom
        (bettiOrientedGysinPushforward ℂ (2 * N) (2 * (N + 1)) _ _ oD oW
          (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
            h.analyticInclusion_equivariant (k + 2)) 0 2 (by omega)
          (((borelApproximation (ComplexPoint D̂[X,I]) (k + 2)).singularCochainComplex
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
            ((borelApproximation (ComplexPoint D̂[X,I]) (k + 2)).constSingularCocycle ℂ
              (𝟙 _)))) =
        -((borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) 2 (k + 2)
          (by omega)).symm h.pHat) := by
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
  let φhatS : W[X,I] ⟶ X ⊗ Pline := masterBlowupBlowdown X I
  let φS : W[X,I] ⟶ X := φhatS ≫ fst X Pline
  let jS : D̂[X,I] ⟶ W[X,I] := masterBlowupExceptionalι X I
  let iZS : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  let πSchemeS : (E[X,I]).subscheme ⟶ I.subscheme :=
    ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom ≫
      Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι ≫ g.centerIso.hom
  have centerOverS : g.centerIso.hom ≫ I.subschemeι =
      (C[X,I]).subschemeι ≫ (fst X Pline).left := by
    have he : (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
    simpa only [Category.assoc, he, Category.comp_id] using
      congrArg (fun u => u ≫ (fst X Pline).left) g.centerIso_over
  have projectionOverS : πSchemeS ≫ I.subschemeι = jS.left ≫ φS.left := by
    let e := ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom
    let sndC := Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let fstC := Limits.pullback.fst (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let p := (fst X Pline).left
    have hs : sndC ≫ g.centerIso.hom ≫ I.subschemeι =
        fstC ≫ (C[X,I]).blowUpπ ≫ p := by
      rw [centerOverS]
      dsimp only [sndC, fstC]
      rw [Limits.pullback.condition_assoc]
    have hassoc : πSchemeS ≫ I.subschemeι =
        e ≫ sndC ≫ g.centerIso.hom ≫ I.subschemeι := by
      change (e ≫ sndC ≫ g.centerIso.hom) ≫ I.subschemeι = _
      simp only [Category.assoc]
    rw [hassoc, hs, ← Category.assoc e fstC]
    have hef : e ≫ fstC = (E[X,I]).subschemeι :=
      (C[X,I]).comapIso_hom_fst (C[X,I]).blowUpπ
    rw [hef]
    change (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ p = jS.left ≫ φhatS.left ≫ p
    simp [jS, φhatS, masterBlowupExceptionalι_left, masterBlowupBlowdown_left]
  let πhatSch : D̂[X,I] ⟶ Z[X,I] := Over.homMk πSchemeS (by
    change πSchemeS ≫ I.subschemeι ≫ X.hom = (D̂[X,I]).hom
    rw [← Category.assoc, projectionOverS, Category.assoc, φS.w, jS.w])
  have hφS : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap φS (t • w) = t • Point.continuousMap φS w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map φS (t • w) = Point.map φS w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        φhatS ≫ fst X Pline = w ≫ φhatS ≫ fst X Pline
    have he : g.action.smul ≫ φhatS = ((T).X ◁ φhatS) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ fst X Pline =
        SemiCartesianMonoidalCategory.snd (T).X (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ φhatS) ≫ fst X Pline := by simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  have hiS : πhatSch ≫ iZS = jS ≫ φS := by
    apply Over.OverMorphism.ext
    exact projectionOverS
  have hπS : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
      Point.continuousMap πhatSch (t • y) = t • Point.continuousMap πhatSch y := by
    intro t y
    apply Over.OverMorphism.ext
    apply (cancel_mono I.subschemeι).1
    change ((Point.map πhatSch (t • y)) ≫ iZS).left =
      ((Point.map πhatSch y) ≫ iZS).left
    change (((t • y) ≫ πhatSch) ≫ iZS).left = ((y ≫ πhatSch) ≫ iZS).left
    simp only [Category.assoc, hiS]
    change (Point.continuousMap φS (Point.continuousMap jS (t • y))).left =
      (Point.continuousMap φS (Point.continuousMap jS y)).left
    rw [h.analyticInclusion_equivariant, hφS]
    rfl
  have hπhatIdS : πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
      masterBlowupExceptionalι X I ≫
        (masterBlowupBlowdown X I ≫ fst X Pline) := hiS
  let data := degenerationBorelStageGeometryData X hX I r hr hcodim g h
  let stage := data.2.2.2 (2 * l.val + q + 2)
  let hgeo := stage.2.2.2.2.2.2
  letI := stage.1
  letI := stage.2.1
  letI := stage.2.2.1
  letI := stage.2.2.2.1
  letI := stage.2.2.2.2.1
  letI := stage.2.2.2.2.2.1
  letI := hgeo.1
  letI := hgeo.2.1
  letI := (complexChartRealCharts (data.1 + (2 * l.val + q + 2))
      (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2)))
  letI := (complexChartRealCharts (data.1 + (2 * l.val + q + 2) + 1)
      (borelApproximation (ComplexPoint W[X,I]) (2 * l.val + q + 2)))
  have he := exceptionalStage_normalClass_eq_neg_pHatStage X hX I g h data.1
    data.2.1 data.2.2.1 (2 * l.val + q + 2) (by omega)
    stage.1 stage.2.1 stage.2.2.1
    stage.2.2.2.1
    stage.2.2.2.2.1
    stage.2.2.2.2.2.1 hgeo
  let G (d : type_of% data)
      (u : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) (2 * l.val + q))) :
      ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) (2 * l.val + q + 2)) := by
    let st := d.2.2.2 (2 * l.val + q + 2)
    letI := st.1
    letI := st.2.1
    letI := st.2.2.1
    letI := st.2.2.2.1
    letI := st.2.2.2.2.1
    letI := st.2.2.2.2.2.1
    letI := st.2.2.2.2.2.2.1
    letI := st.2.2.2.2.2.2.2.1
    letI := complexChartRealCharts (d.1 + (2 * l.val + q + 2))
      (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2))
    letI := complexChartRealCharts (d.1 + (2 * l.val + q + 2) + 1)
      (borelApproximation (ComplexPoint W[X,I]) (2 * l.val + q + 2))
    exact (equivariantComplexGysinPushforward (2 * l.val + q) (d.1 + (2 * l.val + q + 2))
      (complexChartTauOrientationData (d.1 + (2 * l.val + q + 2))
        (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2)))
      (complexChartTauOrientationData (d.1 + (2 * l.val + q + 2) + 1)
        (borelApproximation (ComplexPoint W[X,I]) (2 * l.val + q + 2)))
      (Point.continuousMap (masterBlowupExceptionalι X I)) h.analyticInclusion_equivariant
      (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) (2 * l.val + q)
        (2 * l.val + q + 2) (2 * l.val + q) (by omega) (by omega))).hom u
  let u : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) (2 * l.val + q)) :=
    (show q = 2 * l.val + q by omega) ▸
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap (Point.continuousMap πhatSch) hπS q ≫
          finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) q) q).hom (bZ q m))
  let oldData : type_of% data :=
    (fun {a b : type_of% data} (_ : a = b) => b)
      (degenerationBorelStageGeometryData_eq_choose X hX I r hr hcodim g h)
  refine ⟨πhatSch, hπS, hπhatIdS, data.1 + (2 * l.val + q + 2), stage.1,
    stage.2.1, stage.2.2.1,
    stage.2.2.2.1,
    (complexChartRealCharts (data.1 + (2 * l.val + q + 2))
      (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2))),
    (complexChartRealCharts (data.1 + (2 * l.val + q + 2) + 1)
      (borelApproximation (ComplexPoint W[X,I]) (2 * l.val + q + 2))),
    (complexChartTauOrientationData (data.1 + (2 * l.val + q + 2))
      (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2))),
    (complexChartTauOrientationData (data.1 + (2 * l.val + q + 2) + 1)
      (borelApproximation (ComplexPoint W[X,I]) (2 * l.val + q + 2))),
    ?_⟩
  delta actualSliceFamily
  dsimp only
  refine ⟨u, by omega, hgeo.2.2.1, ?_, ?_, he⟩
  ·
    change _ = G data _
    rw [congrArg G (degenerationBorelStageGeometryData_eq_choose X hX I r hr hcodim g h)]
    dsimp only [G]
    refine (congrArg _ (dif_pos hl)).trans ?_
    apply congr_fun
    apply congrArg (fun f : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) (2 * l.val + q) ⟶
        borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) (2 * l.val + q + 2) => ⇑f.hom)
    let oldStage := oldData.2.2.2 (2 * l.val + q + 2)
    letI := oldStage.1
    letI := oldStage.2.1
    letI := oldStage.2.2.1
    letI := oldStage.2.2.2.1
    letI := oldStage.2.2.2.2.1
    letI := oldStage.2.2.2.2.2.1
    letI := oldStage.2.2.2.2.2.2.1
    letI := oldStage.2.2.2.2.2.2.2.1
    exact equivariantComplexGysinPushforward_complexOrientation_compat
      (2 * l.val + q) (oldData.1 + (2 * l.val + q + 2))
      (Point.continuousMap (masterBlowupExceptionalι X I)) h.analyticInclusion_equivariant
  · first
      | exact eqRec_heq_self _ _
      | exact (eqRec_heq_iff_heq).2 HEq.rfl
      | exact cast_heq _ _



/-- Restriction calculation for the exceptional slice integrand: assuming the
finite-stage self-intersection equation for the defining pushforward data of an
exceptional slice class, its restriction to the fixed centre is the negative
`(l + 1)`-st cup power of the restricted hyperplane class cupped with the pulled
back centre basis class, at stage `2 * l + q + 2`. The stage data are the defining
ones, returned with the degree bound, the stage closed-embedding proof and the
pushforward presentation of the slice class. -/
theorem actualSliceFamily_snd_centerRestriction_of_stageSelfIntersection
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
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I])))
    (σ : Z[X,I] ⟶ D̂[X,I])
    (hσ : σ ≫ masterBlowupExceptionalι X I = g.centerComponent) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    ∀ (hσT : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      Point.continuousMap σ (t • z) = t • Point.continuousMap σ z)
      (hcenterT : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
        Point.continuousMap g.centerComponent (t • z) =
          t • Point.continuousMap g.centerComponent z)
      (q : ℕ) (l : Fin (r - 1)) (m : ιZ q),
      let k := 2 * l.val + q + 2
      let BZ := borelApproximation (ComplexPoint Z[X,I]) k
      let pσ : Hℂ BZ 2 :=
        (borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) 2 k (by omega)).symm
          ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap σ) hσT 2).hom h.pHat)
      let φ := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) k) q).hom (bZ q m)
      ∃ (N : ℕ) (dT2 : T2Space (borelApproximation (ComplexPoint D̂[X,I]) ((2 * l.val + q) + 2)))
        (dCompact : CompactSpace
          (borelApproximation (ComplexPoint D̂[X,I]) ((2 * l.val + q) + 2)))
        (wT2 : T2Space (borelApproximation (ComplexPoint W[X,I]) ((2 * l.val + q) + 2)))
        (wCompact : CompactSpace
          (borelApproximation (ComplexPoint W[X,I]) ((2 * l.val + q) + 2)))
        (dReal : ChartedSpace (Fin (2 * N) → ℝ)
          (borelApproximation (ComplexPoint D̂[X,I]) ((2 * l.val + q) + 2)))
        (wReal : ChartedSpace (Fin (2 * (N + 1)) → ℝ)
          (borelApproximation (ComplexPoint W[X,I]) ((2 * l.val + q) + 2))),
        letI := dT2
        letI := dCompact
        letI := wT2
        letI := wCompact
        letI := dReal
        letI := wReal
        ∃ (oD : TauCeti.HomologicalOrientation
              (borelApproximation (ComplexPoint D̂[X,I]) ((2 * l.val + q) + 2))
              (Fin (2 * N) → ℝ) (2 * N))
          (oW : TauCeti.HomologicalOrientation
              (borelApproximation (ComplexPoint W[X,I]) ((2 * l.val + q) + 2))
              (Fin (2 * (N + 1)) → ℝ) (2 * (N + 1)))
          (α : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) (2 * l.val + q))),
          (2 * l.val + q ≤ 2 * N) ∧
          (Topology.IsClosedEmbedding
            (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
              h.analyticInclusion_equivariant ((2 * l.val + q) + 2))) ∧
          c.2.1 q l m =
            (equivariantComplexGysinPushforward (2 * l.val + q) N oD oW
              (Point.continuousMap (masterBlowupExceptionalι X I))
              h.analyticInclusion_equivariant
              (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) (2 * l.val + q)
                ((2 * l.val + q) + 2) (2 * l.val + q) (by omega) (by omega))).hom α ∧
          ∀ (hA : let lift : ↥((borelApproximation (ComplexPoint D̂[X,I])
                ((2 * l.val + q) + 2)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * l.val + q)) :=
              (LinearEquiv.ofBijective
                (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
                    (ModuleCat.of ℂ ℂ) (2 * l.val + q)).map
                  (finiteModelInclusion (ComplexPoint D̂[X,I]) (2 * l.val + q)
                    ((2 * l.val + q) + 2) (by omega)).op).hom)
                (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) (2 * l.val + q)
                  ((2 * l.val + q) + 2) (2 * l.val + q) (by omega) (by omega))).symm α
            let unitS : ↥((borelApproximation (ComplexPoint D̂[X,I])
                ((2 * l.val + q) + 2)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0) :=
              ((borelApproximation (ComplexPoint D̂[X,I])
                  ((2 * l.val + q) + 2)).singularCochainComplex
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
                ((borelApproximation (ComplexPoint D̂[X,I])
                    ((2 * l.val + q) + 2)).constSingularCocycle ℂ (𝟙 _))
            let eStage : ↥((borelApproximation (ComplexPoint D̂[X,I])
                ((2 * l.val + q) + 2)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :=
              (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ)
                (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
                  h.analyticInclusion_equivariant ((2 * l.val + q) + 2)) 2).hom
                (bettiOrientedGysinPushforward ℂ (2 * N) (2 * (N + 1)) _ _ oD oW
                  (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
                    h.analyticInclusion_equivariant ((2 * l.val + q) + 2)) 0 2 (by omega) unitS)
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ)
                (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
                  h.analyticInclusion_equivariant ((2 * l.val + q) + 2))
                ((2 * l.val + q) + 2)).hom
                ((equivariantComplexGysinPushforward (2 * l.val + q) N oD oW
                  (Point.continuousMap (masterBlowupExceptionalι X I))
                  h.analyticInclusion_equivariant
                  (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) (2 * l.val + q)
                    ((2 * l.val + q) + 2) (2 * l.val + q) (by omega) (by omega))).hom α) =
              (borelApproximation (ComplexPoint D̂[X,I])
                ((2 * l.val + q) + 2)).singularCup ℂ ((λ_ _).inv) ((λ_ _).hom)
                (2 * l.val + q) 2 ((2 * l.val + q) + 2) (by omega) lift eStage),
            (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent)
                hcenterT (2 * l.val + q + 2)).hom
                ((equivariantComplexGysinPushforward (2 * l.val + q) N oD oW
                  (Point.continuousMap (masterBlowupExceptionalι X I))
                  h.analyticInclusion_equivariant
                  (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) (2 * l.val + q)
                    ((2 * l.val + q) + 2) (2 * l.val + q) (by omega) (by omega))).hom α) =
              -(BZ.singularCup ℂ ((λ_ _).inv) ((λ_ _).hom) (2 * (l.val + 1)) q k (by omega)
                ((singularCohomologyCupPower BZ pσ).val (l.val + 1)) φ) := by
  dsimp only
  intro hσT hcenterT q l m
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
  have hcenterφ : g.centerComponent ≫ masterBlowupBlowdown X I ≫ fst X Pline =
      (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) := by
    apply Over.OverMorphism.ext
    have he : (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
    change g.centerComponent.left ≫ (masterBlowupBlowdown X I).left ≫
        (fst X Pline).left = I.subschemeι
    rw [← Category.assoc, g.center_over, Category.assoc, he, Category.comp_id]
  have hsec : ∀ πhatSch : D̂[X,I] ⟶ Z[X,I],
      πhatSch ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
        masterBlowupExceptionalι X I ≫ (masterBlowupBlowdown X I ≫ fst X Pline) →
      ∀ z : ComplexPoint Z[X,I],
        Point.continuousMap πhatSch (Point.continuousMap σ z) = z := by
    intro πhatSch hπhatId z
    have hπσ : σ ≫ πhatSch = 𝟙 Z[X,I] := by
      have hπσZ : (σ ≫ πhatSch) ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
          (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) := by
        rw [Category.assoc, hπhatId, ← Category.assoc, hσ, hcenterφ]
      apply Over.OverMorphism.ext
      apply (cancel_mono I.subschemeι).1
      rw [Over.id_left, Category.id_comp]
      exact congrArg (fun f => f.left) hπσZ
    change (z ≫ σ) ≫ πhatSch = z
    rw [Category.assoc, hπσ, Category.comp_id]
  have hcjσ : ∀ z : ComplexPoint Z[X,I],
      Point.continuousMap g.centerComponent z =
        Point.continuousMap (masterBlowupExceptionalι X I) (Point.continuousMap σ z) := by
    intro z
    change z ≫ g.centerComponent = (z ≫ σ) ≫ masterBlowupExceptionalι X I
    rw [Category.assoc, hσ]
  by_cases hlv : l.val = 0
  · obtain ⟨πhatSch, hπS, hπhatId, N, dT2, dCompact, wT2, wCompact, dReal, wReal, oD, oW, α,
        hbound, hclosed, hceq, hα, he⟩ :=
      actualSliceFamily_snd_stageData_zero X hX I r hr hcodim g h bX bZ hUnitX hUnitZ q l hlv m
    refine ⟨N, dT2, dCompact, wT2, wCompact, dReal, wReal, oD, oW, α, hbound, hclosed, hceq,
      fun hA => ?_⟩
    exact borelStage_centerRestriction_of_selfIntersection
      (Point.continuousMap (masterBlowupExceptionalι X I)) h.analyticInclusion_equivariant
      (Point.continuousMap σ) hσT (Point.continuousMap g.centerComponent) hcenterT hcjσ
      (Point.continuousMap πhatSch) hπS (fun _ _ => rfl) (hsec πhatSch hπhatId) h.pHat q
      l.val (bZ q m) _ _ _ hA he
      (borelStage_integrandLift_zero (Point.continuousMap πhatSch) hπS (fun _ _ => rfl)
        h.pHat q l.val (2 * l.val + q) hlv (by omega) rfl (bZ q m) α hα)
  · -- Use the projection and cup product from the definition of the slice itself.
    delta actualSliceFamily
    extract_lets
    expose_names
    dsimp only
    have hπhatId : π ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
        masterBlowupExceptionalι X I ≫ (masterBlowupBlowdown X I ≫ fst X Pline) := by
      apply Over.OverMorphism.ext
      exact projectionOver
    have hπσ := hsec π hπhatId
    have hlift := borelStage_integrandLift_pos (Point.continuousMap π) hπ (fun _ _ => rfl)
      h.pHat q l.val hlv (bZ q m)
    -- Work at the very stage chosen by the slice construction. Only the orientations
    -- need to be compared with the ones in the normal-class formula.
    let data := (fun {A : Sort _} {a b : A} (_ : a = b) => b)
      (degenerationBorelStageGeometryData_eq_choose X hX I r hr hcodim g h)
    let k := 2 * l.val + q
    let N := data.1 + (k + 2)
    let stage := data.2.2.2 (k + 2)
    let hgeo := stage.2.2.2.2.2.2
    letI := stage.1
    letI := stage.2.1
    letI := stage.2.2.1
    letI := stage.2.2.2.1
    letI := stage.2.2.2.2.1
    letI := stage.2.2.2.2.2.1
    letI := hgeo.1
    letI := hgeo.2.1
    have he := exceptionalStage_normalClass_eq_neg_pHatStage X hX I g h data.1
      data.2.1 data.2.2.1 (k + 2) (by omega) stage.1 stage.2.1 stage.2.2.1
      stage.2.2.2.1 stage.2.2.2.2.1 stage.2.2.2.2.2.1 hgeo
    have hcompat := equivariantComplexGysinPushforward_complexOrientation_compat k N
      (Point.continuousMap (masterBlowupExceptionalι X I)) h.analyticInclusion_equivariant
    have hpush := congrArg (fun f : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) k ⟶
        borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) (k + 2) => ⇑f.hom) hcompat
    let α : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) k) :=
        (borelApproximation (ComplexPoint D̂[X,I]) k).singularCup ℂ
          (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl
          ((singularCohomologyCupPower
            (borelApproximation (ComplexPoint D̂[X,I]) k)
            ((LinearEquiv.ofBijective
              (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ)
                (finiteModelInclusion (ComplexPoint D̂[X,I]) 2 k (by omega)) 2).hom
              (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) 2 k 2
                (by omega) (by decide))).symm h.pHat)).val l.val)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (πB k) q).hom (bZ q m))
    refine ⟨N, stage.1, stage.2.1, stage.2.2.1, stage.2.2.2.1,
      complexChartRealCharts N (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)),
      complexChartRealCharts (N + 1) (borelApproximation (ComplexPoint W[X,I]) (k + 2)),
      complexChartTauOrientationData N (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)),
      complexChartTauOrientationData (N + 1) (borelApproximation (ComplexPoint W[X,I]) (k + 2)),
      α, by omega, hgeo.2.2.1, ?_, fun hA => ?_⟩
    · refine (congrArg _ (dite_eq_right hlv)).trans ?_
      exact congrFun hpush α
    exact borelStage_centerRestriction_of_selfIntersection
      (Point.continuousMap (masterBlowupExceptionalι X I)) h.analyticInclusion_equivariant
      (Point.continuousMap σ) hσT (Point.continuousMap g.centerComponent) hcenterT hcjσ
      (Point.continuousMap π) hπ (fun _ _ => rfl) hπσ h.pHat q
      l.val (bZ q m) _ _ _ hA he hlift

end HodgeAtoms
