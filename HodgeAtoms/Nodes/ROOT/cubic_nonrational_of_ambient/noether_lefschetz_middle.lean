module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.hodge_classes_in_line
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.noether_lefschetz_middle_hyperplane_square_mem_hodge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component.api.mem_hodgeComponentULift_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_class_bridge
public import HodgeAtoms.Nodes.def.cubic_fourfold
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree.api
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import TauCeti.Topology.Separation.Sigma

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Middle-degree part of Noether-Lefschetz general: the degree-four Hodge classes equal the
rational line spanned by the hyperplane square. -/
@[blueprint "noether_lefschetz_middle"]
theorem noetherLefschetzMiddle
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (_h : cubicHodgeClassesInHyperplaneSquareLine F hF hhom hsmooth) :
    let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
    let i : X ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : AlgebraicGeometry.Smooth X.hom := hsmooth
    letI : AlgebraicGeometry.IsClosedImmersion i.left :=
      cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := HodgeAtoms.hyperplaneClass X i
    let power := (HodgeAtoms.singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1
    let XT := TopCat.of (ComplexPoint X)
    let unlift (K : Type) [Field K] (m : ℕ) :
        (TopCat.singularCohomology (ModuleCat.of K (ULift.{0} K)) K
          (ModuleCat.of K (ULift.{0} K)) XT m) ≅
        (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) XT m) :=
      (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) m).mapIso
        (singularCochainULiftIso K XT).1
    letI : AlgebraicGeometry.IsIntegral X.left :=
      (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    letI : IsProjective X.hom :=
      (cubicHypersurface_isIntegral F hF hhom hsmooth).2.2
    let Y : SmoothProjectiveComplexVariety := ⟨X.left, X.hom⟩
    let T := TopCat.of Y.analyticPoint
    let HQU : ℕ → Type := fun n ↦
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
    let pure : ∀ p : ℕ, HodgeStructure.Pure (HQU (2 * p)) (2 * p) := fun p ↦
      (pureHodgeStructureDegree Y p)
    let Hdg : ∀ p : ℕ, Submodule ℚ (HQU (2 * p)) := fun p ↦
      HodgeStructure.Pure.hodgeClasses p (pure p)
    let powerU : ∀ a : ℕ, HQU (2 * a) := fun a ↦ by
      have h := (unlift ℚ (2 * a)).inv (power a)
      exact h
    Hdg 2 = Submodule.span ℚ {powerU 2} := by
  intro X i P power XT unlift Y T HQU pure Hdg powerU
  apply le_antisymm
  · intro x hx
    change x ∈ HodgeStructure.Pure.hodgeClasses 2 (pure 2) at hx
    have : Smooth X.hom := hsmooth
    have : AlgebraicGeometry.IsIntegral X.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    have : IsProjective X.hom := (cubicHypersurface_isIntegral F hF hhom hsmooth).2.2
    have : SmoothOfRelativeDimension 4 X.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    let d : ℕ := TopologicalSpace.dim X.left
    have : SmoothOfRelativeDimension d X.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom)
    have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X) :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint X))
    have : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint X) :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ∞ (ComplexPoint X))
    let _ : ChartedSpace (Fin d → ℂ) Y.analyticPoint := by
      change ChartedSpace (Fin d → ℂ) (ComplexPoint X)
      infer_instance
    have : IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y.analyticPoint := by
      change IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)
      infer_instance
    have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint := by
      change IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X)
      infer_instance
    have : CompactSpace Y.analyticPoint := by
      change CompactSpace (ComplexPoint X)
      infer_instance
    have : T2Space Y.analyticPoint :=
      @AlgebraicGeometry.IsProjective.complexPoint_t2Space Y.over
        (inferInstanceAs (IsProjective Y.structureMap))
    let HC : ℕ → Type := fun n ↦
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
    let _ : ∀ n, Module ℚ (HC n) := fun n ↦ Module.compHom (HC n) (algebraMap ℚ ℂ)
    have hTower : IsScalarTower ℚ ℂ (HC 4) := inferInstance
    have hPiece :
        (pure 2).piece 2 2 = Submodule.comap
          ((complexCoefficients Y.analyticPoint 4).1.1.liftBaseChange ℂ)
          (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint 2 2) :=
      (pureHodgeStructureDegree_piece Y 2)
    have hxU : (complexCoefficients Y.analyticPoint 4).1.1 x ∈
        hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint 2 2 := by
      rw [@HodgeAtoms.pureHodgeClass_eq_inverseImage _ _
        inferInstance inferInstance inferInstance inferInstance inferInstance hTower 2
        ((complexCoefficients Y.analyticPoint 4).1.1)
        (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint 2 2) (pure 2) hPiece] at hx
      exact hx
    have hxD : ((unlift ℂ 4).hom.hom) ((complexCoefficients (ComplexPoint X) 4).1.1 x) ∈
        (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 2 2 :=
      (HodgeAtoms.mem_hodgeComponentULift_iff (E := Fin d → ℂ)
        (ComplexPoint X) 2 2 ((complexCoefficients (ComplexPoint X) 4).1.1 x)).1 hxU
    have hd : d = 4 := SmoothOfRelativeDimension.dim_eq (f := X.hom) 4
    have htransport : ∀ (k : ℕ) (hk : k = 4) [SmoothOfRelativeDimension k X.hom]
        [IsManifold 𝓘(ℝ, Fin k → ℂ) ∞ (ComplexPoint X)],
        ((unlift ℂ 4).hom.hom) ((complexCoefficients (ComplexPoint X) 4).1.1 x) ∈
          (deRhamClass (E := Fin k → ℂ) (ComplexPoint X)).2 2 2 →
        ((unlift ℂ 4).hom.hom) ((complexCoefficients (ComplexPoint X) 4).1.1 x) ∈
          (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 2 2 := by
      rintro k rfl _ _ hmem
      exact hmem
    have hx4 : ((unlift ℂ 4).hom.hom) ((complexCoefficients (ComplexPoint X) 4).1.1 x) ∈
        (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 2 2 :=
      htransport d hd hxD
    have hcc4 :
        (complexCoefficients (ComplexPoint X) 4).1.1 =
          ((singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint X))).1.2 4).hom := by
      have h1 := (complexCoefficients (ComplexPoint X) 4).2.1
      have h2 := (rationalToComplexBettiCoefficients
        (TopCat.of (ComplexPoint X))).2.2.1 4
      exact (congrArg Prod.fst h1).trans
        (congrArg (fun f => ModuleCat.Hom.hom f) h2)
    have hx_id : (unlift ℚ 4).inv.hom ((unlift ℚ 4).hom.hom x) = x :=
      congrArg (fun f => ModuleCat.Hom.hom f x) (unlift ℚ 4).hom_inv_id
    have hxSpan : (unlift ℚ 4).hom.hom x ∈ Submodule.span ℚ {power 2} := by
      apply _h
      change ((unlift ℂ 4).hom.hom)
          (((singularCoefficientChange (algebraMap ℚ ℂ) XT).1.2 4).hom
            ((unlift ℚ 4).inv.hom ((unlift ℚ 4).hom.hom x))) ∈
        (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 2 2
      rw [hx_id, ← hcc4]
      exact hx4
    rw [Submodule.mem_span_singleton] at hxSpan ⊢
    rcases hxSpan with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hinv := congrArg (fun y => (unlift ℚ 4).inv.hom y) hq
    simp only [map_smul] at hinv
    rw [hx_id] at hinv
    exact hinv
  · apply Submodule.span_le.2
    rintro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact noetherLefschetzMiddle_hyperplane_square_mem_hodge F hF hhom hsmooth _h

end HodgeAtoms
