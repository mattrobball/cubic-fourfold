module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The rational exceptional hyperplane class maps to `hKir.p`. -/
theorem exceptionalRationalP_toComplex_eq_kirwanP
    {X : Over Base} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses g) :
    rationalToComplexCohomology
        (TopCat.of (ComplexPoint
          (Over.mk (I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.hom))))) 2
        ((cochainModelComparison ℚ _ 2).hom
          (integralToRationalCohomology _ 2
            (@algebraicLineBundleFirstChernClass _ _
              hKir.ordinaryDivisorSmooth hKir.ordinaryDivisorHausdorff
              hKir.ordinaryDivisorSecondCountable
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                   I.exceptionalDivisor.subschemeι).obj
                  (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
                    g.ordinaryCartier.toInvertibleSheaf)))))) =
      hKir.p := by
  letI := hKir.ordinaryDivisorSmooth
  letI := hKir.ordinaryDivisorHausdorff
  letI := hKir.ordinaryDivisorSecondCountable
  letI := hKir.ordinaryAmbientSmooth
  letI := hKir.ordinaryAmbientHausdorff
  letI := hKir.ordinaryAmbientSecondCountable
  have hcoeff : ∀ a : AlgebraicTopology.Singular.Cohomology ℤ
        (TopCat.of (ComplexPoint
          (Over.mk (I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.hom))))) 2,
      rationalToComplexCohomology _ 2 ((cochainModelComparison ℚ _ 2).hom
        (integralToRationalCohomology _ 2 a)) =
        complexIntegralClass _ 2 a := by
    intro a
    rw [integralToRationalCohomology_apply]
    change rationalToComplexCohomology _ 2
      (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ _ 2).hom
        (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ _ 2).inv
          ((integralCoefficientMap _ 2).hom ((cochainModelComparison ℤ _ 2).hom a)))) =
      complexIntegralClass _ 2 a
    have hcancel := CategoryTheory.Iso.inv_hom_id_apply (cochainModelComparison ℚ _ 2)
      ((integralCoefficientMap _ 2).hom ((cochainModelComparison ℤ _ 2).hom a))
    calc rationalToComplexCohomology _ 2
          (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ _ 2).hom
            (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ _ 2).inv
              ((integralCoefficientMap _ 2).hom ((cochainModelComparison ℤ _ 2).hom a)))) =
        rationalToComplexCohomology _ 2
          ((integralCoefficientMap _ 2).hom ((cochainModelComparison ℤ _ 2).hom a)) :=
        congrArg _ hcancel
      _ = complexIntegralClass _ 2 a := rfl
  have hc1 : @algebraicLineBundleFirstChernClass _
        _ hKir.ordinaryDivisorSmooth hKir.ordinaryDivisorHausdorff
        hKir.ordinaryDivisorSecondCountable
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
             I.exceptionalDivisor.subschemeι).obj
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
              g.ordinaryCartier.toInvertibleSheaf))) =
      @algebraicLineBundleFirstChernClass _
        _ hKir.ordinaryDivisorSmooth hKir.ordinaryDivisorHausdorff
        hKir.ordinaryDivisorSecondCountable
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
           I.exceptionalDivisor.subschemeι).obj
          g.ordinaryCartier.toInvertibleSheaf) := by
    let jOver : (Over.mk (I.exceptionalDivisor.subschemeι ≫
          (Over.mk (I.blowUpπ ≫ X.hom)).hom)) ⟶
        (Over.mk (I.blowUpπ ≫ X.hom)) :=
      Over.homMk I.exceptionalDivisor.subschemeι rfl
    have hdualB := algebraicLineBundleFirstChernClass_dual
      (Over.mk (I.blowUpπ ≫ X.hom)) hKir.ordinaryAmbientDimension
      g.ordinaryCartier.toInvertibleSheaf
    have hpullD := algebraicLineBundleFirstChernClass_pullback
      (Over.mk (I.exceptionalDivisor.subschemeι ≫
        (Over.mk (I.blowUpπ ≫ X.hom)).hom))
      (Over.mk (I.blowUpπ ≫ X.hom))
      hKir.ordinaryDivisorDimension hKir.ordinaryAmbientDimension
      jOver
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
        g.ordinaryCartier.toInvertibleSheaf)
    have hpullL := algebraicLineBundleFirstChernClass_pullback
      (Over.mk (I.exceptionalDivisor.subschemeι ≫
        (Over.mk (I.blowUpπ ≫ X.hom)).hom))
      (Over.mk (I.blowUpπ ≫ X.hom))
      hKir.ordinaryDivisorDimension hKir.ordinaryAmbientDimension
      jOver
      g.ordinaryCartier.toInvertibleSheaf
    calc @algebraicLineBundleFirstChernClass _
          _ hKir.ordinaryDivisorSmooth hKir.ordinaryDivisorHausdorff
          hKir.ordinaryDivisorSecondCountable
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
               I.exceptionalDivisor.subschemeι).obj
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
                g.ordinaryCartier.toInvertibleSheaf)))
        = - @algebraicLineBundleFirstChernClass _
          _ hKir.ordinaryDivisorSmooth hKir.ordinaryDivisorHausdorff
          hKir.ordinaryDivisorSecondCountable
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
             I.exceptionalDivisor.subschemeι).obj
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
              g.ordinaryCartier.toInvertibleSheaf)) :=
          algebraicLineBundleFirstChernClass_dual _ _ _
      _ = - AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap jOver))
            (@algebraicLineBundleFirstChernClass
              (Over.mk (I.blowUpπ ≫ X.hom)) _
              hKir.ordinaryAmbientSmooth hKir.ordinaryAmbientHausdorff
              hKir.ordinaryAmbientSecondCountable
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
                g.ordinaryCartier.toInvertibleSheaf)) :=
          congrArg Neg.neg hpullD.symm
      _ = - AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap jOver))
            (- @algebraicLineBundleFirstChernClass
              (Over.mk (I.blowUpπ ≫ X.hom)) _
              hKir.ordinaryAmbientSmooth hKir.ordinaryAmbientHausdorff
              hKir.ordinaryAmbientSecondCountable
              g.ordinaryCartier.toInvertibleSheaf) :=
          congrArg (fun x => - AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap jOver)) x) hdualB
      _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap jOver))
            (@algebraicLineBundleFirstChernClass
              (Over.mk (I.blowUpπ ≫ X.hom)) _
              hKir.ordinaryAmbientSmooth hKir.ordinaryAmbientHausdorff
              hKir.ordinaryAmbientSecondCountable
              g.ordinaryCartier.toInvertibleSheaf) := by
          rw [map_neg, neg_neg]
      _ = @algebraicLineBundleFirstChernClass _
          _ hKir.ordinaryDivisorSmooth hKir.ordinaryDivisorHausdorff
          hKir.ordinaryDivisorSecondCountable
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
             I.exceptionalDivisor.subschemeι).obj
            g.ordinaryCartier.toInvertibleSheaf) := hpullL
  rw [hcoeff]
  have hc1' : @algebraicLineBundleFirstChernClass
        (Over.mk (I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.hom))) _
        hKir.ordinaryDivisorSmooth hKir.ordinaryDivisorHausdorff
        hKir.ordinaryDivisorSecondCountable
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
             I.exceptionalDivisor.subschemeι).obj
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
              g.ordinaryCartier.toInvertibleSheaf))) =
      @algebraicLineBundleFirstChernClass
        (Over.mk (I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.hom))) _
        hKir.ordinaryDivisorSmooth hKir.ordinaryDivisorHausdorff
        hKir.ordinaryDivisorSecondCountable
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
           I.exceptionalDivisor.subschemeι).obj
          g.ordinaryCartier.toInvertibleSheaf) := hc1
  rw [hc1']
  exact hKir.p_firstChern.symm

end HodgeAtoms
