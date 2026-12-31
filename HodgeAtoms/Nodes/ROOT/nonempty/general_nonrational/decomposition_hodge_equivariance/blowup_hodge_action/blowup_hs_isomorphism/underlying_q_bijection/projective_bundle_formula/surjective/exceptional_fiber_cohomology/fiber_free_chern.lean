module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_conjugation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_conjugation2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_conjugation3
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.c1_euler_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import SymplecticGeometry.Geometry.Manifold.Projectivization.TwistCore
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_free_chern_final

public section

open AlgebraicGeometry CategoryTheory Bundle
open scoped Manifold VectorBundle.ComplexToReal

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

/-- For complex projective space of dimension `k + 1 >= 1` over `C`, the projectivization of
`C^(k + 2)`, the rational first Chern class of `O(1)`, pulled back to the projectivization
along the homogeneous coordinates, is the negative of the rational Euler class of the
standard twist. -/
theorem projectiveSpaceChernPullback_euler (k : ℕ)
    [SmoothOfRelativeDimension (k + 1)
      (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))).hom]
    [T2Space (ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))))]
    [SecondCountableTopology (ComplexPoint
      (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))))]
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf
      (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))).left)
    (hN : N.obj = (Scheme.Modules.pullback (Limits.pullback.snd
        (Limits.terminal.from (Spec (CommRingCat.of ℂ))) (Limits.terminal.from
          (Proj (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ)))))).obj
        (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ)) 1))
    (p : TopCat.of (Projectivization ℂ (Fin (k + 2) → ℂ)) ⟶ TopCat.of (ComplexPoint
      (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ))))))
    (hp : p = TopCat.ofHom
      ⟨AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := k + 1),
        AlgebraicGeometry.ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩) :
  letI : ∀ b : Projectivization ℂ (Fin (k + 2) → ℂ), TopologicalSpace ((Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1).Fiber b) :=
    fun b => VectorBundleCore.topologicalSpaceFiber (Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1) b
  letI : ∀ b : Projectivization ℂ (Fin (k + 2) → ℂ), AddCommGroup ((Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1).Fiber b) :=
    fun b => VectorBundleCore.addCommGroupFiber (Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1) b
  letI : ∀ b : Projectivization ℂ (Fin (k + 2) → ℂ), Module ℂ ((Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1).Fiber b) :=
    fun b => VectorBundleCore.moduleFiber (Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1) b
  letI : ∀ b : Projectivization ℂ (Fin (k + 2) → ℂ), Module ℝ ((Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1).Fiber b) :=
    fun b => Module.compHom ((Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1).Fiber b) (algebraMap ℝ ℂ)
  letI : FiberBundle ℂ ((Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1).Fiber) := VectorBundleCore.fiberBundle (Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1)
  letI : VectorBundle ℂ ℂ ((Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1).Fiber) := VectorBundleCore.vectorBundle (Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1)
  (TopCat.singularCohomologyMap p 2).hom
      (invertibleSheafRationalHyperplane
          (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))) (k + 1) N) =
      -(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso ℚ (TopCat.of (Projectivization ℂ (Fin (k + 2) → ℂ)))).1).hom
      ((singularCoefficientChange (Int.castRingHom ℚ)
        (TopCat.of (Projectivization ℂ (Fin (k + 2) → ℂ)))).1.2 2
        (TauCeti.complexEulerClass (r := 0) ℂ (Projectivization.twistCore (n := k + 1) 1).Fiber
          (Module.finrank_self ℂ)))) := by
  subst hp
  obtain ⟨M, hM⟩ := N
  subst hN
  have hrat := (invertibleSheafRationalHyperplane_eq (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))) (k + 1) ⟨_, hM⟩).trans
    (congrArg (fun c => (integralCoefficientMap (TopCat.of (ComplexPoint
        (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))))) 2).hom
      ((cochainModelComparison ℤ (TopCat.of (ComplexPoint
        (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))))) 2).hom c))
      (algebraicLineBundleFirstChernClass_eq_integralFirstChernClass
        (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))) (k + 1) ⟨_, hM⟩))
  rw [hrat]
  have hstep := projectiveHyperplaneChernEulerPullback k
  simp only [sheafSingularComparisonWithChernClass_snd] at hstep
  exact hstep

/-- The homogeneous-coordinate homeomorphism from standard complex projective space of
dimension `k + 1 >= 1` over `C`, the projectivization of `C^(k + 2)`, onto the complex points
of projective space of dimension `k + 1` over `C` pulls the rational first Chern class of
`O(1)` back to the negative of the standard hyperplane class. -/
theorem projectiveSpaceChernPullback (k : ℕ)
    [SmoothOfRelativeDimension (k + 1)
      (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))).hom]
    [T2Space (ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))))]
    [SecondCountableTopology (ComplexPoint
      (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))))]
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf
      (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))).left)
    (hN : N.obj = (Scheme.Modules.pullback (Limits.pullback.snd
        (Limits.terminal.from (Spec (CommRingCat.of ℂ))) (Limits.terminal.from
          (Proj (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ)))))).obj
        (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ)) 1))
    (p : TopCat.of (Projectivization ℂ (Fin (k + 2) → ℂ)) ⟶ TopCat.of (ComplexPoint
      (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ))))))
    (hp : p = TopCat.ofHom
      ⟨AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := k + 1),
        AlgebraicGeometry.ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩) :
    (TopCat.singularCohomologyMap (TopCat.ofHom
        (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1)).toContinuousMap) 2).hom
      ((TopCat.singularCohomologyMap p 2).hom
        (invertibleSheafRationalHyperplane
          (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))) (k + 1) N)) =
      -projectiveSpaceRationalHyperplane (k + 1) :=
  (congrArg (TopCat.singularCohomologyMap (TopCat.ofHom
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1)).toContinuousMap) 2).hom
    (projectiveSpaceChernPullback_euler k N hN p hp)).trans
    ((map_neg _ _).trans (congrArg Neg.neg (exceptionalFiberFreeChernFinal k)))

/-- A line bundle on a smooth variety over `C` of relative dimension `k + 1 >= 1` identified
with projective space of dimension `k + 1` over `C`, the projectivization of `C^(k + 2)`,
restricting to `O(1)`: its rational first Chern class pulls back along the homogeneous
coordinates to the negative of the standard hyperplane class. -/
theorem projectiveSpaceIsoChernPullback (k : ℕ) (P : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension (k + 1) P.hom] [T2Space (ComplexPoint P)]
    [SecondCountableTopology (ComplexPoint P)]
    (Lz : TauCeti.AlgebraicGeometry.InvertibleSheaf P.left)
    (φ : ProjectiveSpace (Fin (k + 2)) (Spec (CommRingCat.of ℂ)) ≅ P.left)
    (hφπ : φ.hom ≫ P.hom = ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))
    (hφO1 : Nonempty ((Scheme.Modules.pullback φ.hom).obj Lz.obj ≅
      (Scheme.Modules.pullback
          (Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
            (Limits.terminal.from
              (Proj (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ)))))).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ)) 1)))
    (u : TauCeti.ComplexProjectiveSpace (k + 1) ≃ₜ ComplexPoint P)
    (hu : ∀ x, u x = Point.continuousMap (Over.homMk φ.hom hφπ)
      (AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
        (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1) x))) :
    (TopCat.singularCohomologyMap (TopCat.ofHom u.toContinuousMap) 2).hom
        (invertibleSheafRationalHyperplane P (k + 1) Lz) =
      -projectiveSpaceRationalHyperplane (k + 1) := by
  let Y : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))
  let projMap : Y.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ)) :=
    Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
      (Limits.terminal.from
        (Proj (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ))))
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ)))
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ)) 1) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (fun i : Fin (k + 1 + 1) => MvPolynomial.X i)
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i))
      (AlgebraicGeometry.ComplexProjectiveSpace.iSup_coordinateBasicOpen_eq_top (k + 1)) 1
  let N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left :=
    ⟨(Scheme.Modules.pullback projMap).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ)) 1),
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback _ _⟩
  have : SmoothOfRelativeDimension (k + 1) Y.hom :=
    projective_space_smooth_relative_dimension (k + 1)
  have : T2Space (ComplexPoint Y) :=
    AlgebraicGeometry.ComplexProjectiveSpace.instT2SpaceProjectiveSpaceComplexPoint (k + 1)
  have : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (k + 1) → ℂ) (ComplexPoint Y)
  let φOver : Y ⟶ P := Over.homMk φ.hom hφπ
  have stepA : (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap φOver)) 2).hom
        (invertibleSheafRationalHyperplane P (k + 1) Lz) =
      invertibleSheafRationalHyperplane Y (k + 1) ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom).obj Lz) := by
    rw [invertibleSheafRationalHyperplane_eq P (k + 1) Lz,
      invertibleSheafRationalHyperplane_eq Y (k + 1)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom).obj Lz)]
    have hnat := integralCoefficientMap_cochainModelComparison_natural 2
      (TopCat.ofHom (Point.continuousMap φOver))
      (algebraicLineBundleFirstChernClass P (k + 1) Lz)
    show ((forget₂ (ModuleCat ℚ) AddCommGrpCat).map
        (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap φOver)) 2)).hom
        ((integralCoefficientMap (TopCat.of (ComplexPoint P)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint P)) 2).hom
            (algebraicLineBundleFirstChernClass P (k + 1) Lz))) = _
    rw [← hnat]
    congr 2
    exact algebraicLineBundleFirstChernClass_pullback Y P (k + 1) (k + 1) φOver Lz
  have stepB : invertibleSheafRationalHyperplane Y (k + 1)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom).obj Lz) =
      invertibleSheafRationalHyperplane Y (k + 1) N := by
    rw [invertibleSheafRationalHyperplane_eq Y (k + 1)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom).obj Lz),
      invertibleSheafRationalHyperplane_eq Y (k + 1) N]
    congr 2
    exact algebraicLineBundleFirstChernClass_of_iso Y (k + 1) hφO1
  let p : TopCat.of (Projectivization ℂ (Fin (k + 2) → ℂ)) ⟶ TopCat.of (ComplexPoint Y) :=
    TopCat.ofHom ⟨AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
      (n := k + 1),
      AlgebraicGeometry.ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩
  have huTop : TopCat.ofHom u.toContinuousMap =
      TopCat.ofHom (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization
        (k + 1)).toContinuousMap ≫ p ≫ TopCat.ofHom (Point.continuousMap φOver) := by
    ext x : 1
    exact hu x
  rw [huTop, TopCat.singularCohomologyMap_comp_apply]
  refine (congrArg (TopCat.singularCohomologyMap (TopCat.ofHom
    (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization
      (k + 1)).toContinuousMap) 2).hom
    ((TopCat.singularCohomologyMap_comp_apply p (TopCat.ofHom (Point.continuousMap φOver)) 2
      (invertibleSheafRationalHyperplane P (k + 1) Lz)).trans
      (congrArg (TopCat.singularCohomologyMap p 2).hom (stepA.trans stepB)))).trans ?_
  exact projectiveSpaceChernPullback k N rfl p rfl

/-- The homogeneous-coordinate homeomorphism from standard complex projective space to
the complex points of a free fiber projective bundle pulls the rational hyperplane class
back to the negative of the standard rational hyperplane class. -/
theorem exceptionalFiberFreeChern (k : ℕ)
    (Nz : (Spec (CommRingCat.of ℂ)).Modules) [SheafOfModules.IsQuasicoherent Nz]
    (hNz : Scheme.Modules.isFiniteLocallyFree _ Nz)
    [SmoothOfRelativeDimension (k + 1)
      (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))).property)).hom]
    [T2Space (ComplexPoint (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))).property)))]
    [SecondCountableTopology
      (ComplexPoint (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))).property)))]
    (φ : ProjectiveSpace (Fin (k + 2)) (Spec (CommRingCat.of ℂ)) ≅
      @Scheme.Modules.projectiveBundle _ (SheafOfModules.dual Nz) (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))).property)
    (hφπ : φ.hom ≫ @Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))).property =
      ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))
    (hφO1 : Nonempty ((Scheme.Modules.pullback φ.hom).obj
        (HodgeAtoms.Stack.schemeTautologicalO1
          (HodgeAtoms.Stack.dualQuasicoherent
            (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
              (Spec (CommRingCat.of ℂ))))).obj ≅
      (Scheme.Modules.pullback
          (Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
            (Limits.terminal.from
              (Proj (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ)))))).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (k + 2)) (ULift.{0, 0} ℤ)) 1)))
    (u : TauCeti.ComplexProjectiveSpace (k + 1) ≃ₜ
      ComplexPoint (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))).property)))
    (hu : ∀ x, u x = Point.continuousMap (Over.homMk φ.hom hφπ)
      (AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
        (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1) x))) :
    (TopCat.singularCohomologyMap (TopCat.ofHom u.toContinuousMap) 2).hom
        (invertibleSheafRationalHyperplane (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))).property))
          (k + 1)
          (HodgeAtoms.Stack.schemeTautologicalO1
            (HodgeAtoms.Stack.dualQuasicoherent
              (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
                (Spec (CommRingCat.of ℂ)))))) =
      -projectiveSpaceRationalHyperplane (k + 1) := by
  exact projectiveSpaceIsoChernPullback k
    (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))).property))
    (HodgeAtoms.Stack.schemeTautologicalO1
      (HodgeAtoms.Stack.dualQuasicoherent
        (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))))
    φ hφπ hφO1 u hu

end HodgeAtoms
