module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general
public import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.hodge_classes_in_line
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.noether_lefschetz_middle
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component.api.mem_hodgeComponentULift_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_class_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree.api
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Data.FinEnum.Option
import Mathlib.LinearAlgebra.TensorProduct.Graded.External
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.List
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
import TauCeti.Topology.Algebra.Module.Complexification

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A smooth cubic fourfold whose rational degree-four Hodge classes lie in the line of the
hyperplane square is Noether-Lefschetz general. -/
@[blueprint "noether_lefschetz_general_of_hodge_line"]
theorem noetherLefschetzGeneral_of_hodgeLine
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (_h : cubicHodgeClassesInHyperplaneSquareLine F hF hhom hsmooth) :
    letI : SmoothOfRelativeDimension 4 ((«def.cubic_fourfold» F hF hhom hsmooth).2.1).hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    noetherLefschetzGeneral F hF hhom hsmooth := by
  unfold noetherLefschetzGeneral
  intro X i P power XT unlift Y T HQU pure Hdg powerU a ha
  by_cases h2 : a = 2
  · have hMid := noetherLefschetzMiddle F hF hhom hsmooth _h
    subst h2
    exact hMid
  · have hlow : a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 := by omega
    have hLow := lowDegreeHodgeClasses F hF hhom hsmooth a hlow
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
    have hTower : IsScalarTower ℚ ℂ (HC (2 * a)) := inferInstance
    have hPiece :
        (pure a).piece a a = Submodule.comap
          ((complexCoefficients Y.analyticPoint (2 * a)).1.1.liftBaseChange ℂ)
          ((two_mul a).symm ▸ hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint a a) :=
      (pureHodgeStructureDegree_piece Y a)
    have hd : d = 4 := SmoothOfRelativeDimension.dim_eq (f := X.hom) 4
    have hmem_cast : ∀ (m : ℕ) (e : a + a = m) (z : HC m),
        z ∈ (e ▸ hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint X) a a : Submodule ℂ (HC m)) ↔
        ((unlift ℂ m).hom.hom z) ∈
          (e ▸ (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 a a : Submodule ℂ _) := by
      rintro m rfl z
      exact HodgeAtoms.mem_hodgeComponentULift_iff (E := Fin d → ℂ) (ComplexPoint X) a a z
    have htransport : ∀ (k : ℕ) (hk : k = 4) [SmoothOfRelativeDimension k X.hom]
        [IsManifold 𝓘(ℝ, Fin k → ℂ) ∞ (ComplexPoint X)]
        (m : ℕ) (e : a + a = m)
        (w : TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) XT m),
        w ∈ (e ▸ (deRhamClass (E := Fin k → ℂ) (ComplexPoint X)).2 a a : Submodule ℂ _) ↔
        w ∈ (e ▸ (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 a a : Submodule ℂ _) := by
      rintro k rfl _ _ m rfl w
      rfl
    let _ : ∀ k, Module ℚ ↥(XT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
      fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let _ : ∀ k, Module ℚ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k).obj (Opposite.op (TopCat.of (ComplexPoint X)))) :=
      fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    have hLow_iff : ∀ (m : ℕ) (e : a + a = m)
        (y : TopCat.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) XT m)
        (p0 : TopCat.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) XT m),
        (e.symm ▸ p0 = Nat.two_mul a ▸ power a) →
        (((HodgeAtoms.rationalToComplexCohomology XT m).toRatLinearMap y ∈
          (e ▸ (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 a a : Submodule ℂ _)) ↔
        y ∈ Submodule.span ℚ {p0}) := by
      rintro m rfl y p0 hp0
      dsimp only at hp0
      have hLow' := SetLike.ext_iff.mp hLow y
      rw [hp0]
      exact hLow'
    ext x
    change x ∈ HodgeStructure.Pure.hodgeClasses a (pure a) ↔ x ∈ Submodule.span ℚ {powerU a}
    rw [@HodgeAtoms.pureHodgeClass_eq_inverseImage _ _
      inferInstance inferInstance inferInstance inferInstance inferInstance hTower a
      ((complexCoefficients Y.analyticPoint (2 * a)).1.1)
      ((two_mul a).symm ▸ hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint a a) (pure a) hPiece]
    change (complexCoefficients (ComplexPoint X) (2 * a)).1.1 x ∈
        ((two_mul a).symm ▸ hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint X) a a :
          Submodule ℂ (HC (2 * a))) ↔
      x ∈ Submodule.span ℚ {powerU a}
    rw [hmem_cast (2 * a) (two_mul a).symm, htransport d hd (2 * a) (two_mul a).symm]
    have hx_id : (unlift ℚ (2 * a)).inv.hom ((unlift ℚ (2 * a)).hom.hom x) = x :=
      congrArg (fun f => ModuleCat.Hom.hom f x) (unlift ℚ (2 * a)).hom_inv_id
    have hrat :
        (HodgeAtoms.rationalToComplexCohomology XT (2 * a)).toRatLinearMap
            ((unlift ℚ (2 * a)).hom.hom x) =
          (unlift ℂ (2 * a)).hom.hom ((complexCoefficients (ComplexPoint X) (2 * a)).1.1 x) := by
      have h1 := congrArg Prod.fst (complexCoefficients (ComplexPoint X) (2 * a)).2.1
      change (unlift ℂ (2 * a)).hom.hom
          (((rationalToComplexBettiCoefficients XT).1.2.1 (2 * a)).hom
            ((unlift ℚ (2 * a)).inv.hom ((unlift ℚ (2 * a)).hom.hom x))) = _
      rw [hx_id, h1]
      rfl
    rw [← hrat, hLow_iff (2 * a) (two_mul a).symm ((unlift ℚ (2 * a)).hom.hom x) (power a) rfl]
    simp only [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [← hx_id]
      change q • (unlift ℚ (2 * a)).inv.hom (power a) = _
      rw [← LinearMap.map_smul]
      exact congrArg (unlift ℚ (2 * a)).inv.hom hq
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hp_id : (unlift ℚ (2 * a)).hom.hom (powerU a) = power a :=
        congrArg (fun f => ModuleCat.Hom.hom f (power a)) (unlift ℚ (2 * a)).inv_hom_id
      rw [← hp_id, ← LinearMap.map_smul]
      exact congrArg (unlift ℚ (2 * a)).hom.hom hq

end HodgeAtoms