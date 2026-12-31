module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.invariant_divisor_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_gysin_iso
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "Wbl[" X "," I "]" => Over.mk ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "D̂[" X "," I "]" =>
  Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

/-- Stage normal class of the exceptional divisor of the master blowup: on finite Borel
stage models with the complex atlases of `degenerationBorelStageComplexGeometry` and the
complex-chart orientations, the pullback along the stage exceptional inclusion of the
Betti Gysin pushforward of the unit class is minus the stable stage representative of
the exceptional hyperplane class `p̂`. -/
theorem exceptionalStage_normalClass_eq_neg_pHatStage
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    ∀ (n : ℕ) (hd : SmoothOfRelativeDimension n (D̂[X,I]).hom)
      (hw : SmoothOfRelativeDimension (n + 1) (W[X,I]).hom),
    letI := hd
    letI := hw
    ∀ (s : ℕ) (hs : 2 ≤ s)
      (dT2 : T2Space (borelApproximation (ComplexPoint D̂[X,I]) s))
      (dCompact : CompactSpace (borelApproximation (ComplexPoint D̂[X,I]) s))
      (wT2 : T2Space (borelApproximation (ComplexPoint W[X,I]) s))
      (wCompact : CompactSpace (borelApproximation (ComplexPoint W[X,I]) s))
      (cD : ChartedSpace (Fin (n + s) → ℂ) (borelApproximation (ComplexPoint D̂[X,I]) s))
      (cW : ChartedSpace (Fin (n + s + 1) → ℂ) (borelApproximation (ComplexPoint W[X,I]) s)),
      letI := dT2
      letI := dCompact
      letI := wT2
      letI := wCompact
      letI := cD
      letI := cW
      let jB := borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant s
      ∀ (hStage : IsManifold 𝓘(ℂ, Fin (n + s) → ℂ) ω
            (borelApproximation (ComplexPoint D̂[X,I]) s) ∧
          IsManifold 𝓘(ℂ, Fin (n + s + 1) → ℂ) ω
            (borelApproximation (ComplexPoint W[X,I]) s) ∧
          Topology.IsClosedEmbedding jB ∧
          Manifold.IsImmersion 𝓘(ℂ, Fin (n + s) → ℂ) 𝓘(ℂ, Fin (n + s + 1) → ℂ) ω jB ∧
          ∀ i : Fin (s + 1),
            IsLocalDiffeomorph (N := borelApproximation (ComplexPoint D̂[X,I]) s)
              (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin n → ℂ))
              𝓘(ℂ, Fin (n + s) → ℂ) ω (affineSection (ComplexPoint D̂[X,I]) s i) ∧
            IsLocalDiffeomorph (N := borelApproximation (ComplexPoint W[X,I]) s)
              (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
              𝓘(ℂ, Fin (n + s + 1) → ℂ) ω (affineSection (ComplexPoint W[X,I]) s i)),
        letI := hStage.1
        letI := hStage.2.1
        letI := complexChartRealCharts (n + s)
          (borelApproximation (ComplexPoint D̂[X,I]) s)
        letI := complexChartRealCharts (n + s + 1)
          (borelApproximation (ComplexPoint W[X,I]) s)
        let oD := complexChartTauOrientationData (n + s)
          (borelApproximation (ComplexPoint D̂[X,I]) s)
        let oW := complexChartTauOrientationData (n + s + 1)
          (borelApproximation (ComplexPoint W[X,I]) s)
        let unitS : ↥((borelApproximation (ComplexPoint D̂[X,I]) s).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0) :=
          ((borelApproximation (ComplexPoint D̂[X,I]) s).singularCochainComplex
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
            ((borelApproximation (ComplexPoint D̂[X,I]) s).constSingularCocycle ℂ (𝟙 _))
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) jB 2).hom
          (bettiOrientedGysinPushforward ℂ (2 * (n + s)) (2 * (n + s + 1)) _ _ oD oW
            jB 0 2 (by omega) unitS) =
          -((borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) 2 s hs).symm
            h.pHat) := by
  let actD := g.exceptionalAction
  let _ : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  have _ := complexPoint_continuousSMul D̂[X,I]
  let actW := g.action
  let _ : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  have _ := complexPoint_continuousSMul W[X,I]
  let act : ModObj (T).X Wbl[X,I] :=
    letI : IsMonHom (Iso.refl (T).X).hom := show IsMonHom (𝟙 (T).X) from inferInstance
    ModObj.ofIso (Iso.refl (T).X) (masterBlowupIso X I)
  let _ : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Wbl[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint Wbl[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  have _ := complexPoint_continuousSMul Wbl[X,I]
  intro n hd hw s hs dT2 dCompact wT2 wCompact cD cW jB hStage oD oW unitS
  have _ := hStage.1
  have _ := hStage.2.1
  let α : W[X,I] ≅ Wbl[X,I] := masterBlowupIso X I
  let j : D̂[X,I] ⟶ Wbl[X,I] := Over.homMk (E[X,I]).subschemeι rfl
  have hjα : masterBlowupExceptionalι X I ≫ α.hom = j := masterBlowupExceptionalι_comp_iso X I
  have hw' : SmoothOfRelativeDimension (n + 1) (Wbl[X,I]).hom := by
    have h1 : α.inv.left ≫ (W[X,I]).hom = (Wbl[X,I]).hom := Over.w α.inv
    have h2 : IsIso α.inv.left := inferInstanceAs (IsIso ((Over.forget S).map α.inv))
    rw [← h1]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension (n + 1)) α.inv.left (W[X,I]).hom).2 hw
  have hd' : SmoothOfRelativeDimension n ((E[X,I]).subschemeι ≫ (Wbl[X,I]).hom) := hd
  have hα (t : ℂˣ) (y : ComplexPoint W[X,I]) :
      Point.continuousMap α.hom (t • y) = t • Point.continuousMap α.hom y := by
    show (t • y) ≫ α.hom = lift (ClosedPointAction.pointsEquiv.symm t) (y ≫ α.hom) ≫
      ((𝟙 (T).X ⊗ₘ α.inv) ≫ g.action.smul ≫ α.hom)
    have h' : (t • y) = lift (ClosedPointAction.pointsEquiv.symm t) y ≫ g.action.smul := rfl
    rw [h', lift_map_assoc, Category.comp_id, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hcomp (y : ComplexPoint D̂[X,I]) : Point.continuousMap j y =
      Point.continuousMap α.hom (Point.continuousMap (masterBlowupExceptionalι X I) y) := by
    show Point.map j y = Point.map α.hom (Point.map (masterBlowupExceptionalι X I) y)
    rw [← hjα, Point.map_comp_apply]
  have hj (t : ℂˣ) (y : ComplexPoint D̂[X,I]) :
      Point.continuousMap j (t • y) = t • Point.continuousMap j y :=
    (hcomp (t • y)).trans ((congrArg (Point.continuousMap α.hom)
      (h.analyticInclusion_equivariant t y)).trans ((hα t _).trans
        (congrArg (t • ·) (hcomp y).symm)))
  obtain ⟨σ, hinv, hzero, hcoord⟩ := exists_invariant_divisorSection
    ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom) (n + 1) n act (E[X,I]) g.deformationCartier
    h.idealLinearization h.idealLinearization_inclusion h.divisorLinearization
    h.divisorLinearization_dual h.analyticDivisor
  have key := stage_gysin_one_restriction_of_iso (masterBlowupExceptionalι X I)
    h.analyticInclusion_equivariant α hα j hj hjα _ h.analyticDivisor.lift
    h.analyticDivisor.lift_one h.analyticDivisor.lift_mul h.analyticDivisor.lift_continuous hs
    σ hinv hzero hcoord (fun i ↦ (hStage.2.2.2.2 i).2)
    ⟨hStage.2.2.2.1, hStage.2.2.1.isEmbedding⟩
  have hunit : unitS = TopCat.singularCohomologyZeroOne (k := ℂ)
      (borelApproximation (ComplexPoint D̂[X,I]) s) :=
    (TopCat.singularCohomologyZeroOne_def _).symm
  refine (congrArg (DFunLike.coe _) (congrArg (DFunLike.coe _) hunit)).trans (key.trans ?_)
  exact ((congrArg Neg.neg ((congrArg (borelStabilityEquiv (ModuleCat.of ℂ ℂ)
    (ComplexPoint D̂[X,I]) 2 s hs).symm h.pHat_restriction).trans (map_neg _ _))).trans
      (neg_neg _)).symm

end HodgeAtoms
