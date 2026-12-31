module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import Mathlib.RingTheory.Coalgebra.Hom

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.tensor_additivity"]
theorem rationalAlgebraicLineBundleFirstChernClass_tensor_additivity
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.LocallyOfFiniteType Y.hom]
    [AlgebraicGeometry.QuasiCompact Y.hom]
    (hSeparated : AlgebraicGeometry.Scheme.IsSeparated Y.left)
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    rationalAlgebraicLineBundleFirstChernClass Y hSeparated
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M) =
      rationalAlgebraicLineBundleFirstChernClass Y hSeparated L +
        rationalAlgebraicLineBundleFirstChernClass Y hSeparated M := by
  classical
  let hLM := rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique
    Y hSeparated (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M)
  let hL := rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique Y hSeparated L
  let hM := rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique Y hSeparated M
  let cL := Classical.choose hL.exists
  let cM := Classical.choose hM.exists
  change Classical.choose hLM.exists = cL + cM
  apply Eq.symm
  apply hLM.unique
  · intro n U d hclopen hpair hcover hrel i
    have hLlocal := (Classical.choose_spec hL.exists) n U d hclopen hpair hcover hrel i
    have hMlocal := (Classical.choose_spec hM.exists) n U d hclopen hpair hcover hrel i
    change (ModuleCat.Hom.hom
      (TopCat.singularCohomologyMap
        (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (U i)))) 2))
        (cL + cM) = _
    have hmap :
        (ModuleCat.Hom.hom
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (U i)))) 2))
            (cL + cM) =
          (ModuleCat.Hom.hom
            (TopCat.singularCohomologyMap
              (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (U i)))) 2)) cL +
          (ModuleCat.Hom.hom
            (TopCat.singularCohomologyMap
              (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (U i)))) 2)) cM := by
      exact (ModuleCat.Hom.hom
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (U i)))) 2)).map_add cL cM
    change (ModuleCat.Hom.hom
      (TopCat.singularCohomologyMap
        (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (U i)))) 2)) cL = _ at hLlocal
    change (ModuleCat.Hom.hom
      (TopCat.singularCohomologyMap
        (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (U i)))) 2)) cM = _ at hMlocal
    rw [hmap, hLlocal, hMlocal]
    let Yi := ComplexPoint.openScheme Y (U i)
    let π := ComplexPoint.openInclusion Y (U i)
    letI : AlgebraicGeometry.SmoothOfRelativeDimension (d i) Yi.hom := by
      change AlgebraicGeometry.SmoothOfRelativeDimension (d i) ((U i).ι ≫ Y.hom)
      exact hrel i
    letI : AlgebraicGeometry.LocallyOfFiniteType Yi.hom := by
      change AlgebraicGeometry.LocallyOfFiniteType ((U i).ι ≫ Y.hom)
      infer_instance
    letI : AlgebraicGeometry.QuasiCompact Yi.hom :=
      openScheme_quasiCompact_of_clopen Y (U i) (hclopen i)
    letI : T2Space (ComplexPoint Yi) :=
      complexPoint_openScheme_t2_of_separated Y hSeparated (U i) (hclopen i)
    letI : SecondCountableTopology (ComplexPoint Yi) :=
      generalAnalyticLineBundle_finite_type_second_countable Yi
    let Li := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback π.left).obj L
    let Mi := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback π.left).obj M
    let Ni := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback π.left).obj
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M)
    let Xi := TopCat.of (ComplexPoint Yi)
    let q (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Yi.left) :=
      (integralCoefficientMap Xi 2).hom
        ((cochainModelComparison ℤ Xi 2).hom
          (algebraicLineBundleFirstChernClass Yi (d i) N))
    have hIso : algebraicLineBundleFirstChernClass Yi (d i) Ni =
        algebraicLineBundleFirstChernClass Yi (d i)
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct Li Mi) := by
      exact algebraicLineBundleFirstChernClass_eq_of_iso Yi (d i)
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTensorProductIso π.left L M)
    have hTensor := algebraicLineBundleFirstChernClass_tensor Yi (d i) Li Mi
    have hLocal : q Ni = q Li + q Mi := by
      dsimp [q]
      rw [hIso, hTensor]
      simp only [map_add]
    change q Li + q Mi = q Ni
    exact hLocal.symm
  · exact Classical.choose_spec hLM.exists

end HodgeAtoms
