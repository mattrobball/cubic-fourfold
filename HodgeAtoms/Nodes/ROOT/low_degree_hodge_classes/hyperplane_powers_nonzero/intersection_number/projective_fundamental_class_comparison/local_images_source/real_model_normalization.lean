module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.FundamentalClass
public import HodgeConjecture.Mathlib.Topology.Category.TopPair
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.CategoryTheory.Iso
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.tau_ceti_sign
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.simplex_class_bridge
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular TauCeti

namespace HodgeAtoms

/-- For every `n`, at the origin of Euclidean real `(n + 1)`-space, the
local orientation selected by the standard basis orientation, transported to the standard
punctured pair with `ULift ℤ` coefficients identified with `ℤ`, is
`(-1) ^ (n * (n + 1) / 2)` times the standard real local class in degree `n + 1`. -/
@[blueprint "projective_fundamental_class_comparison_real_model_normalization"]
theorem projectiveFundamentalClassComparisonRealModelNormalization (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let hdim : Module.finrank ℝ E = n + 1 := by rw [finrank_euclideanSpace_fin]
    let o := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
    let pairIso : pointComplementPair (0 : E) ≅ puncturedPair ℝ (n + 1) :=
      TopPair.isoOfSubset (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph
        (fun _ => not_congr (EuclideanSpace.equiv (Fin (n + 1)) ℝ).map_eq_zero_iff)
    relativeHomologyMap ℤ (n + 1) pairIso.hom
      ((relativeHomologyULiftIntegralIso (pointComplementPair (0 : E)) (n + 1)).hom
        ((OpenPartialHomeomorph.refl E).localOrientationOfOrientedChart
          (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : E))
          (n := n) o hdim).val) =
      ((-1 : ℤ) ^ (n * (n + 1) / 2)) • standardLocalClass ℤ (n + 1) := by
  intro E hdim o pairIso
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let B : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let eIso : Z ≅ B := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  have hcoeff_hom : ∀ (Q : TopPair.{0}),
      (relativeHomologyULiftIntegralIso Q (n + 1)).hom =
        HomologicalComplex.homologyMap
            (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app
              (TopPair.toSSetPair.obj Q)) (n + 1) ≫
          (relativeHomologyTauCetiIso ℤ Q (n + 1)).inv := by
    intro Q
    unfold relativeHomologyULiftIntegralIso
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
    congr 1
    apply congrArg (HomologicalComplex.homologyMap · (n + 1))
    simp [eIso]
  have hsq : ∀ {P Q : TopPair.{0}} (g : P ⟶ Q),
      TopPair.singularHomologyMap g Z (n + 1) ≫ (relativeHomologyULiftIntegralIso Q (n + 1)).hom =
        (relativeHomologyULiftIntegralIso P (n + 1)).hom ≫
          (relativeHomologyFunctor ℤ (n + 1)).map g := by
    intro P Q g
    have h1 :
        HomologicalComplex.homologyMap
            (((SSetPair.chainComplexFunctor (ModuleCat ℤ)).map eIso.hom).app
              (TopPair.toSSetPair.obj P)) (n + 1) ≫
          TopPair.singularHomologyMap g (ModuleCat.of ℤ ℤ) (n + 1) =
        TopPair.singularHomologyMap g Z (n + 1) ≫
          HomologicalComplex.homologyMap
            (((SSetPair.chainComplexFunctor (ModuleCat ℤ)).map eIso.hom).app
              (TopPair.toSSetPair.obj Q)) (n + 1) := by
      dsimp only [TopPair.singularHomologyMap, SSetPair.homologyMap]
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      exact congrArg (fun φ => HomologicalComplex.homologyMap φ (n + 1))
        ((((SSetPair.chainComplexFunctor (ModuleCat ℤ)).map eIso.hom).naturality
          (TopPair.toSSetPair.map g)).symm)
    have h2 : (relativeHomologyFunctor ℤ (n + 1)).map g ≫
        (relativeHomologyTauCetiIso ℤ Q (n + 1)).hom =
        (relativeHomologyTauCetiIso ℤ P (n + 1)).hom ≫
          TopPair.singularHomologyMap g B (n + 1) :=
      relativeHomologyTauCetiIso_naturality ℤ g (n + 1)
    have h3 : TopPair.singularHomologyMap g B (n + 1) ≫
        (relativeHomologyTauCetiIso ℤ Q (n + 1)).inv =
        (relativeHomologyTauCetiIso ℤ P (n + 1)).inv ≫
          ((relativeHomologyFunctor ℤ (n + 1)).map g) := by
      rw [← cancel_mono (relativeHomologyTauCetiIso ℤ Q (n + 1)).hom, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, h2, Iso.inv_hom_id_assoc]
    rw [hcoeff_hom P, hcoeff_hom Q, ← Category.assoc, ← h1, Category.assoc, h3, Category.assoc]
  have hT := realModelNormalizationTauCeti n
  have hnat := ConcreteCategory.congr_hom (hsq pairIso.hom)
    ((OpenPartialHomeomorph.refl E).localOrientationOfOrientedChart
      (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : E)) (n := n) o hdim).val
  change relativeHomologyMap ℤ (n + 1) pairIso.hom _ = _
  refine (hnat.symm.trans ?_)
  rw [ModuleCat.comp_apply]
  erw [hT]
  rw [map_zsmul, relClass_standardSingularSimplex_eq_standardLocalClass]

end HodgeAtoms
