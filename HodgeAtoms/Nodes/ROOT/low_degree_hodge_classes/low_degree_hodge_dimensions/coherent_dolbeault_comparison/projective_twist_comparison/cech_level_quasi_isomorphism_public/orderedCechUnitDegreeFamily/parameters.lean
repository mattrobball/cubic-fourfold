module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.QuasiIso
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.Topology.Sheaves.Functors
public import HodgeAtoms.Nodes.«def».ordered_cech_complex.degree_iso
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism_public.projectiveSpaceDirectProjSmoothOfRelativeDimension
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism_public.scalarChainEndomorphismGeneric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier_public.analytificationOfModule
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.full_cech_analytification_comparison

/-!
# Parameters of the canonical ordered Čech analytification comparison

Transparent abbreviations for the fixed source complex, target complex, and
degree maps of `orderedCechUnitDegreeFamily`, kept here outside that file's
exposed section.
-/

public section

open TauCeti.CategoryTheory (strictMonoCechComplexFunctor)
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial RingHom
open TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace HodgeAtoms

/-- The source complex parameter of `orderedCechUnitDegreeFamily`: the native ordered
Cech complex of the local-fraction twisting sheaf on the standard opens. -/
noncomputable abbrev orderedCechSourceComplex (k : ℤ) : CochainComplex AddCommGrpCat.{0} ℕ := by
  let gradedC := fun n => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n
  let Y := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) gradedC
  let L : Y.left.Modules := Proj.twistingSheaf gradedC k
  let F : (TopCat.of Y.left).Presheaf AddCommGrpCat :=
    (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of Y.left)).obj
      ((SheafOfModules.toSheaf Y.left.ringCatSheaf).obj L)
  let U : Fin 6 → Opens Y.left.toTopCat := fun i =>
    Proj.basicOpen gradedC (MvPolynomial.X i)
  exact (strictMonoCechComplexFunctor U).obj F

/-- The target complex parameter of `orderedCechUnitDegreeFamily`: the native ordered
Cech complex of the analytic pullback on the inverse-image opens. -/
noncomputable abbrev orderedCechTargetComplex (k : ℤ) : CochainComplex AddCommGrpCat.{0} ℕ := by
  let gradedC := fun n => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n
  letI : GradedRing gradedC := MvPolynomial.gradedAlgebra
  let Y := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) gradedC
  letI : SmoothOfRelativeDimension 5 Y.hom := by
    rw [show Y.hom = Proj.toSpecCoeff gradedC from rfl, Proj.toSpecCoeff_def]
    change SmoothOfRelativeDimension 5
      (Proj.toSpecZero gradedC ≫
        Scheme.Spec.map
          (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toCommRingCatIso.hom.op)
    exact HodgeAtoms.projectiveSpaceDirectProjSmoothOfRelativeDimension
  let L : Y.left.Modules := Proj.twistingSheaf gradedC k
  let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying,
      ComplexPoint.continuous_underlying_to_zariski Y⟩
  let A := HodgeAtoms.analytificationOfModule Y 5 L
  let Ranalytic := (sheafCompose _ (forget₂ CommRingCat RingCat)).obj
    (TauCeti.holomorphicStructureSheaf (modelWithCornersSelf ℂ (Fin 5 → ℂ)) (ComplexPoint Y))
  let G : (TopCat.of (ComplexPoint Y)).Presheaf AddCommGrpCat :=
    (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of (ComplexPoint Y))).obj
      ((SheafOfModules.toSheaf Ranalytic).obj A)
  let V : Fin 6 → Opens (TopCat.of (ComplexPoint Y)) := fun i =>
    (Opens.map a).obj (Proj.basicOpen gradedC (MvPolynomial.X i))
  exact (strictMonoCechComplexFunctor V).obj G

/-- The degree-map parameter of `orderedCechUnitDegreeFamily`: the degree-`q` component of the
chain map made of the alternating extension to the full Čech complex, the full Čech
analytification comparison (the twisting-sheaf form of `TopCat.Hom.cechComplexPullback`), and
restriction to increasing tuples. -/
noncomputable abbrev orderedCechUnitDegreeMap (k : ℤ) :
    ∀ q : ℕ, (orderedCechSourceComplex k).X q ⟶ (orderedCechTargetComplex k).X q := by
  let gradedC := fun n => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n
  letI : GradedRing gradedC := MvPolynomial.gradedAlgebra
  let Y := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) gradedC
  letI : SmoothOfRelativeDimension 5 Y.hom := by
    rw [show Y.hom = Proj.toSpecCoeff gradedC from rfl, Proj.toSpecCoeff_def]
    change SmoothOfRelativeDimension 5
      (Proj.toSpecZero gradedC ≫
        Scheme.Spec.map
          (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toCommRingCatIso.hom.op)
    exact HodgeAtoms.projectiveSpaceDirectProjSmoothOfRelativeDimension
  exact fun q =>
    (((TauCeti.CategoryTheory.fromStrictMonoCechComplex _).app _ ≫
        (fullCechAnalytificationComparison Y 5
          (fun i : Fin 6 => Proj.basicOpen gradedC (MvPolynomial.X i))
          (Proj.twistingSheaf gradedC k)).2.2 ≫
        (TauCeti.CategoryTheory.toStrictMonoCechComplex _).app _ :
      orderedCechSourceComplex k ⟶ orderedCechTargetComplex k)).f q

end HodgeAtoms
