module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.hodge_classes_in_line
public import HodgeAtoms.Nodes.def.cubic_fourfold
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.coefficient_cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.tangent_class.power_one
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.api.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.exceptional_hyperplane_hodge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component.api.mem_hodgeComponentULift_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_class_bridge
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree.api
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import TauCeti.Topology.Separation.Sigma

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The square of the hyperplane class is a rational Hodge class in the pure model. -/
@[blueprint "noether_lefschetz_middle.hyperplane_square_mem_hodge"]
theorem noetherLefschetzMiddle_hyperplane_square_mem_hodge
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
    powerU 2 ∈ Hdg 2 := by
  intros
  rename_i X i P power XT unlift Y T HQU pure Hdg powerU
  change powerU 2 ∈ HodgeStructure.Pure.hodgeClasses 2 (pure 2)
  letI : Smooth X.hom := hsmooth
  letI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  letI : IsProper (standardProjectiveO1 5).1.hom := by
    change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (5 + 1)) ℂ))
    rw [Proj.toSpecCoeff_def]
    exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec 5 ℂ))
  letI : IsProper X.hom := by
    rw [← Over.w i]
    infer_instance
  letI : IsProjective X.hom := (cubicHypersurface_isIntegral F hF hhom hsmooth).2.2
  letI : AlgebraicGeometry.IsIntegral X.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  let d : ℕ := TopologicalSpace.dim X.left
  letI : SmoothOfRelativeDimension d X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom)
  letI : LocallyOfFiniteType X.hom := inferInstance
  letI : QuasiCompact X.hom := inferInstance
  letI : IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X) := inferInstance
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint X))
  letI : SecondCountableTopology (ComplexPoint X) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable X
  have hSeparated : X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from X.hom]
    infer_instance
  let L := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
    (standardProjectiveO1 5).2
  have hHyper : P =
      rationalAlgebraicLineBundleFirstChernClass X hSeparated L := by
    exact HodgeAtoms.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass X i
  have hEtaIntegral : P =
      (integralCoefficientMap (TopCat.of (ComplexPoint X)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X)) 2).hom
          (algebraicLineBundleFirstChernClass X d L)) := by
    rw [hHyper]
    exact HodgeAtoms.rationalFirstChern_eq_of_constantDimension X d hSeparated L
  have hReg :
      complexIntegralClass (TopCat.of (ComplexPoint X)) 2
        (algebraicLineBundleFirstChernClass X d L) ∈
        (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 1 1 :=
    HodgeAtoms.exceptional_hyperplane_hodge X d L
  let P_U := (unlift ℚ 2).inv.hom P
  let jP := (complexCoefficients (ComplexPoint X) 2).1.1 P_U
  have hJ :
      ((unlift ℂ 2).hom.hom) jP =
        complexIntegralClass (TopCat.of (ComplexPoint X)) 2
          (algebraicLineBundleFirstChernClass X d L) := by
    dsimp only [jP, P_U, unlift]
    rw [hEtaIntegral]
    rfl
  have hPType :
      jP ∈ hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint X) 1 1 := by
    apply (HodgeAtoms.mem_hodgeComponentULift_iff (E := Fin d → ℂ)
      (ComplexPoint X) 1 1 jP).2
    rw [hJ]
    exact hReg
  let PC := ((unlift ℂ 2).hom.hom) jP
  let BC := ModuleCat.of ℂ ℂ
  have hPCReg :
      PC ∈ (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 1 1 := by
    change ((unlift ℂ 2).hom.hom) jP ∈ _
    rw [hJ]
    exact hReg
  have hSquare :
      (TopCat.of (ComplexPoint X)).singularCup ℂ
        (λ_ BC).inv (λ_ BC).hom 2 2 4 rfl PC PC ∈
        (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 2 2 := by
    have h := (HodgeAtoms.squareInHodge (E := Fin d → ℂ) (ComplexPoint X)).2.2
      (⟨PC, hPCReg⟩ : (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 1 1)
    exact h
  have hcc (n : ℕ) :
      (complexCoefficients (ComplexPoint X) n).1.1 =
        ((singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint X))).1.2 n).hom := by
    have h1 := (complexCoefficients (ComplexPoint X) n).2.1
    have h2 := (rationalToComplexBettiCoefficients
      (TopCat.of (ComplexPoint X))).2.2.1 n
    exact (congrArg Prod.fst h1).trans
      (congrArg (fun f => ModuleCat.Hom.hom f) h2)
  let c (n : ℕ) :=
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℚ XT).1).inv ≫
      (singularCoefficientChange (algebraMap ℚ ℂ) XT).1.2 n ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ XT).1).hom).hom
  have hPCchange :
      PC = ((unlift ℂ 2).hom.hom)
        (((singularCoefficientChange (algebraMap ℚ ℂ)
          (TopCat.of (ComplexPoint X))).1.2 2).hom P_U) := by
    dsimp only [PC, jP]
    rw [hcc 2]
    rfl
  have hPower :
      ((unlift ℂ 4).hom.hom)
          ((complexCoefficients (ComplexPoint X) 4).1.1 (powerU 2)) =
        (HodgeAtoms.singularCohomologyCupPower (K := ℂ) XT PC).1 2 := by
    rw [hcc 4, hPCchange]
    change c 4 (power 2) =
      (HodgeAtoms.singularCohomologyCupPower (K := ℂ) XT
        (((unlift ℂ 2).hom.hom)
          (((singularCoefficientChange (algebraMap ℚ ℂ) XT).1.2 2).hom P_U))).1 2
    exact (HodgeAtoms.coefficient_cup_power XT P) 2
  have hPowerTwo :
      (HodgeAtoms.singularCohomologyCupPower (K := ℂ) XT PC).1 2 =
        XT.singularCup ℂ (λ_ BC).inv (λ_ BC).hom 2 2 4 (by ring) PC PC := by
    rw [HodgeAtoms.singularCohomologyCupPower_succ XT PC 1,
      HodgeAtoms.tangentClass_power_one XT PC]
  have hPowerType :
      (complexCoefficients (ComplexPoint X) 4).1.1 (powerU 2) ∈
        hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint X) 2 2 := by
    apply (HodgeAtoms.mem_hodgeComponentULift_iff (E := Fin d → ℂ)
      (ComplexPoint X) 2 2 ((complexCoefficients (ComplexPoint X) 4).1.1 (powerU 2))).2
    rw [hPower, hPowerTwo]
    exact hSquare
  let HC : ℕ → Type := fun n ↦
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
  letI : ∀ n, Module ℚ (HC n) := fun n ↦ Module.compHom (HC n) (algebraMap ℚ ℂ)
  haveI hTower : IsScalarTower ℚ ℂ (HC 4) := inferInstance
  letI : ChartedSpace (Fin d → ℂ) Y.analyticPoint := by
    change ChartedSpace (Fin d → ℂ) (ComplexPoint X)
    infer_instance
  letI : IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y.analyticPoint := by
    change IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)
    infer_instance
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint := by
    change IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X)
    exact IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint X))
  letI : CompactSpace Y.analyticPoint := by
    change CompactSpace (ComplexPoint X)
    infer_instance
  have : T2Space Y.analyticPoint :=
    @AlgebraicGeometry.IsProjective.complexPoint_t2Space Y.over
      (inferInstanceAs (IsProjective Y.structureMap))
  have hPiece :
      (pure 2).piece 2 2 = Submodule.comap
        ((complexCoefficients Y.analyticPoint 4).1.1.liftBaseChange ℂ)
        (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint 2 2) := by
    exact (pureHodgeStructureDegree_piece Y 2)
  have hClass : powerU 2 ∈ HodgeStructure.Pure.hodgeClasses 2 (pure 2) := by
    rw [@HodgeAtoms.pureHodgeClass_eq_inverseImage _ _
      inferInstance inferInstance inferInstance inferInstance inferInstance hTower 2
      ((complexCoefficients Y.analyticPoint 4).1.1)
      (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint 2 2) (pure 2) hPiece]
    change (complexCoefficients Y.analyticPoint 4).1.1 (powerU 2) ∈
      hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint 2 2
    exact hPowerType
  exact hClass

end HodgeAtoms
