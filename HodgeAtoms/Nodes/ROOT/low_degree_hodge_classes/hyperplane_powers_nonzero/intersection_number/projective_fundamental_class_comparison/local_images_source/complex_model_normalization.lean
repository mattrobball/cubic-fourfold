module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.ComplexClass
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import TauCeti.LinearAlgebra.Complex.Orientation
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.complex_real_orientation_transport
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.complex_real_pair_map

public section

open AlgebraicTopology.Singular TauCeti CategoryTheory

namespace HodgeAtoms

/-- The local orientation selected by the canonical complex orientation of complex affine
space is the negative of the normalized integral local class. -/
@[blueprint "projective_fundamental_class_comparison_complex_model_normalization"]
theorem projectiveFundamentalClassComparisonComplexModelNormalization :
    let E := EuclideanSpace ℂ (Fin 5)
    let e := EuclideanSpace.equiv (Fin 5) ℂ
    letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
    let hdim : Module.finrank ℝ E = 10 := by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    let o := complexOrientation E
    let o' := Orientation.reindex ℝ E (finCongr (by
      rw [finrank_euclideanSpace_fin] :
        2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 5)) = 10)) o
    let pairIso : pointComplementPair (0 : E) ≅ puncturedPair ℂ 5 :=
      TopPair.isoOfSubset e.toHomeomorph (fun _ => not_congr e.map_eq_zero_iff)
    relativeHomologyMap ℤ 10 pairIso.hom
      ((relativeHomologyULiftIntegralIso (pointComplementPair (0 : E)) 10).hom
        ((OpenPartialHomeomorph.refl E).localOrientationOfOrientedChart
          (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : E))
          (n := 9) o' hdim).val) =
    - standardComplexLocalClass ℤ 5 := by
  dsimp only
  have hconverted :
      relativeHomologyMap ℤ 10
          ((TopPair.isoOfSubset (EuclideanSpace.equiv (Fin 5) ℂ).toHomeomorph
            (fun _ => not_congr (EuclideanSpace.equiv (Fin 5) ℂ).map_eq_zero_iff)).hom ≫
            (standardComplexRealPairIso 5).hom)
          ((relativeHomologyULiftIntegralIso
            (pointComplementPair (0 : EuclideanSpace ℂ (Fin 5))) 10).hom
            ((OpenPartialHomeomorph.refl (EuclideanSpace ℂ (Fin 5))).localOrientationOfOrientedChart
              (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : EuclideanSpace ℂ (Fin 5)))
              (n := 9)
              (Orientation.reindex ℝ (EuclideanSpace ℂ (Fin 5)) (finCongr (by
                rw [finrank_euclideanSpace_fin] :
                  2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 5)) = 10))
                (complexOrientation (EuclideanSpace ℂ (Fin 5))))
              (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin])).val) =
        - standardLocalClass ℤ 10 := by
    rw [projectiveFundamentalClassComparisonComplexRealPairMap]
    rw [AlgebraicTopology.Singular.relativeHomologyMap_comp]
    rw [LinearMap.comp_apply]
    rw [projectiveFundamentalClassComparisonComplexRealOrientationTransport 5 (by omega)]
    have hFin : finCongr (show 2 * 5 = (2 * 5 - 1) + 1 by omega) = Equiv.refl (Fin 10) := by
      ext i
      rfl
    rw [hFin, Orientation.reindex_refl]
    have hreal := projectiveFundamentalClassComparisonRealModelNormalization 9
    have hpow : ((-1 : ℤ) ^ (9 * (9 + 1) / 2)) = -1 := by decide
    rw [hpow] at hreal
    simpa using hreal
  have hstandard :
      relativeHomologyMap ℤ 10 (standardComplexRealPairIso 5).hom
          (standardComplexLocalClass ℤ 5) = standardLocalClass ℤ 10 := by
    change relativeHomologyMap ℤ 10 (standardComplexRealPairIso 5).hom
        (relativeHomologyMap ℤ 10 (standardComplexRealPairIso 5).inv
          (standardLocalClass ℤ 10)) = standardLocalClass ℤ 10
    rw [← LinearMap.comp_apply]
    rw [← AlgebraicTopology.Singular.relativeHomologyMap_comp]
    simp
  have hcombined :
      relativeHomologyMap ℤ 10 (standardComplexRealPairIso 5).hom
          (relativeHomologyMap ℤ 10
            (TopPair.isoOfSubset (EuclideanSpace.equiv (Fin 5) ℂ).toHomeomorph
              (fun _ => not_congr (EuclideanSpace.equiv (Fin 5) ℂ).map_eq_zero_iff)).hom
            ((relativeHomologyULiftIntegralIso
              (pointComplementPair (0 : EuclideanSpace ℂ (Fin 5))) 10).hom
              ((OpenPartialHomeomorph.refl (EuclideanSpace ℂ (Fin 5))).localOrientationOfOrientedChart
                (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : EuclideanSpace ℂ (Fin 5)))
                (n := 9)
                (Orientation.reindex ℝ (EuclideanSpace ℂ (Fin 5)) (finCongr (by
                  rw [finrank_euclideanSpace_fin] :
                    2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 5)) = 10))
                  (complexOrientation (EuclideanSpace ℂ (Fin 5))))
                (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin])).val)) =
        - standardLocalClass ℤ 10 := by
    rw [← LinearMap.comp_apply]
    rw [← AlgebraicTopology.Singular.relativeHomologyMap_comp]
    exact hconverted
  apply (ConcreteCategory.bijective_of_isIso
      (standardComplexRealRelativeHomologyIso ℤ 5).hom).1
  change relativeHomologyMap ℤ 10 (standardComplexRealPairIso 5).hom
      (relativeHomologyMap ℤ 10
        (TopPair.isoOfSubset (EuclideanSpace.equiv (Fin 5) ℂ).toHomeomorph
          (fun _ => not_congr (EuclideanSpace.equiv (Fin 5) ℂ).map_eq_zero_iff)).hom
        ((relativeHomologyULiftIntegralIso
          (pointComplementPair (0 : EuclideanSpace ℂ (Fin 5))) 10).hom
          ((OpenPartialHomeomorph.refl (EuclideanSpace ℂ (Fin 5))).localOrientationOfOrientedChart
            (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : EuclideanSpace ℂ (Fin 5)))
            (n := 9)
            (Orientation.reindex ℝ (EuclideanSpace ℂ (Fin 5)) (finCongr (by
              rw [finrank_euclideanSpace_fin] :
                2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 5)) = 10))
              (complexOrientation (EuclideanSpace ℂ (Fin 5))))
            (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin])).val)) =
    relativeHomologyMap ℤ 10 (standardComplexRealPairIso 5).hom
      (- standardComplexLocalClass ℤ 5)
  have hneg : relativeHomologyMap ℤ 10 (standardComplexRealPairIso 5).hom
      (- standardComplexLocalClass ℤ 5) = - standardLocalClass ℤ 10 := by
    rw [map_neg, hstandard]
  exact hcombined.trans hneg.symm

end HodgeAtoms
