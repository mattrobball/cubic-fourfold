module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import all TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import all TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison.ulift_int_homology_iso_eq_map_iso

@[expose] public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped ContDiff Manifold

attribute [local instance] ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- Child 2 of the fundamental class comparison: the two descriptions of the rational
coefficient change agree on the transported class. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.coefficient_compatibility"]
theorem projectiveFundamentalClassComparisonCoefficientCompatibility :
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    letI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    let X : Type := ComplexPoint P5
    let T : TopCat := TopCat.of X
    let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let res : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ :=
      ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let coeff : Z ⟶ res.obj R :=
      ModuleCat.ofHom
        ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
          ULift.moduleEquiv.toLinearMap)
    let pToCP : TopCat.of (Projectivization ℂ (Fin 6 → ℂ)) ⟶ T :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 5),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 5)⟩
    let fundInt : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).obj Z).obj T :=
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).obj Z).map pToCP).hom
        (projectiveComplexFundamentalClass 5)
    let fundRat : ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * 5)).obj R).obj T :=
      ((Functor.singularHomologyFunctorObjCompIso res R (2 * 5)).inv.app T).hom
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).map coeff).app T |>.hom fundInt)
    let c0 : Homology ℤ T (2 * 5) := (TauCeti.uliftIntHomologyIso T (2 * 5)).hom fundInt
    (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * 5) c0 = fundRat := by
  intro P5 X T R Z res coeff pToCP fundInt fundRat c0
  have hCoeff := (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.2.2.2.2.2.2.2.1 T (2 * 5)
  simp only [Iso.symm_inv,
    CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at hCoeff
  have hChain := (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.1 T
  have hCast := (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).1
  have hcoeff_eq : coeff = (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom ≫ (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).1 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [hCast]
    rfl
  have hc0def : c0 = (TauCeti.uliftIntHomologyIso T (2 * 5)).hom fundInt := rfl
  have hfundRatdef : fundRat = ((Functor.singularHomologyFunctorObjCompIso res R (2 * 5)).inv.app T).hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).map coeff).app T).hom fundInt) := rfl
  have hc0map : c0 = (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).map (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom).app T).hom fundInt := by
    rw [hc0def, uliftIntHomologyIso_eq_mapIso]
    rfl
  rw [hCoeff, hc0map, hfundRatdef, hcoeff_eq]
  simp only [Functor.map_comp, NatTrans.comp_app]
  have hsem : ∀ (M : Homology ℤ T (2 * 5) ⟶ res.obj (Homology ℚ T (2 * 5)))
      (y : Homology ℤ T (2 * 5)),
      ((ModuleCat.semilinearMapAddEquiv (Int.castRingHom ℚ) (Homology ℤ T (2 * 5))
        (Homology ℚ T (2 * 5))).symm M).toAddMonoidHom y = M.hom y := fun M y => rfl
  rw [hsem]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hChain]
  erw [HomologicalComplex.homologyMap_comp]
  erw [Category.assoc]
  erw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]

end HodgeAtoms
