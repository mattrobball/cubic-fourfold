module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_geometric_euler
import HodgeAtoms.Nodes.«def».geometric_line_euler_class.api
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Manifold ContDiff MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The master exceptional divisor class is the complex integral class of the algebraic
first Chern class of the dual exceptional Cartier line on the ordinary blowup: both use the
exponential-sequence convention. -/
theorem masterExceptionalDivisorClass_eq_complexIntegralClass
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := h.ordinaryAmbientSmooth
    letI := h.ordinaryAmbientHausdorff
    letI := h.ordinaryAmbientSecondCountable
    masterExceptionalDivisorClass X I g =
      complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
        (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
          g.ordinaryCartier.toInvertibleSheaf.dual) := by
  letI := h.ordinaryAmbientSmooth
  letI := h.ordinaryAmbientHausdorff
  letI := h.ordinaryAmbientSecondCountable
  have htower : ∀ a : AlgebraicTopology.Singular.Cohomology ℤ
        (TopCat.of (ComplexPoint Bl[X,I])) 2,
      complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2 a =
        singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Bl[X,I])) 2
          ((singularCoefficientChange (Int.castRingHom ℂ)
            (TopCat.of (ComplexPoint Bl[X,I]))).1.2 2
            ((singularCohomologyULiftEquiv ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).symm
              ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).hom a))) := by
    intro a
    have step1 : complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2 a =
        rationalToComplexCohomology (TopCat.of (ComplexPoint Bl[X,I])) 2
          ((integralCoefficientMap (TopCat.of (ComplexPoint Bl[X,I])) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).hom a)) := by
      erw [complexIntegralClass_eq, rationalToComplexCohomology_apply]
    rw [step1]
    erw [rationalToComplexCohomology_apply]
    have hnat := CategoryTheory.ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).map
        (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Bl[X,I]))).1.hom)
      (ModuleCat.restrictScalars (Int.castRingHom ℚ))
    have hInt : (integralCoefficientMap (TopCat.of (ComplexPoint Bl[X,I])) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).hom a) =
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
          (HomologicalComplex.homologyMap (singularCochainULiftIso ℚ
            (TopCat.of (ComplexPoint Bl[X,I]))).1.hom 2)
          (((singularCoefficientChange (Int.castRingHom ℚ)
            (TopCat.of (ComplexPoint Bl[X,I]))).1.2 2).hom
            ((singularCohomologyULiftEquiv ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).symm
              ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).hom a))) := by
      rw [integralCoefficientMap_eq,
        (singularCoefficientChange (Int.castRingHom ℚ) _).2.2 2]
      simp only [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply]
      exact ConcreteCategory.congr_hom hnat _
    have step2 : ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ)
            (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Bl[X,I]))).1).inv.hom
          ((integralCoefficientMap (TopCat.of (ComplexPoint Bl[X,I])) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).hom a)) =
        ((singularCoefficientChange (Int.castRingHom ℚ)
          (TopCat.of (ComplexPoint Bl[X,I]))).1.2 2).hom
          ((singularCohomologyULiftEquiv ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).symm
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).hom a)) := by
      rw [hInt]
      simp only [ModuleCat.restrictScalars.map_apply, Functor.mapIso_inv,
        HomologicalComplex.homologyFunctor_map]
      have hcomp : HomologicalComplex.homologyMap
            (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Bl[X,I]))).1.hom 2 ≫
          HomologicalComplex.homologyMap
            (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Bl[X,I]))).1.inv 2 = 𝟙 _ := by
        rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
          HomologicalComplex.homologyMap_id]
      exact ConcreteCategory.congr_hom hcomp _
    show (((ModuleCat.restrictScalars (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Bl[X,I]))).1).hom).hom
        (((singularCoefficientChange (algebraMap ℚ ℂ)
          (TopCat.of (ComplexPoint Bl[X,I]))).1.2 2).hom
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Bl[X,I]))).1).inv.hom
          ((integralCoefficientMap (TopCat.of (ComplexPoint Bl[X,I])) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).hom a))))) =
      singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Bl[X,I])) 2
        ((singularCoefficientChange (Int.castRingHom ℂ)
          (TopCat.of (ComplexPoint Bl[X,I]))).1.2 2
          ((singularCohomologyULiftEquiv ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).symm
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).hom a)))
    rw [step2, singularCoefficientChange_tower]
    have hring : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
      ext n
      simp
    rw [hring]
    simp only [Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map]
    show (ModuleCat.Hom.hom ((ModuleCat.restrictScalars (algebraMap ℚ ℂ)).map
          (HomologicalComplex.homologyMap (singularCochainULiftIso ℂ _).1.hom 2)))
        (((singularCoefficientChange (Int.castRingHom ℂ) _).1.2 2).hom
          ((singularCohomologyULiftEquiv ℤ _ 2).symm ((cochainModelComparison ℤ _ 2).hom a))) =
      (HomologicalComplex.homologyMap (singularCochainULiftIso ℂ _).1.hom 2).hom
        (((singularCoefficientChange (Int.castRingHom ℂ) _).1.2 2).hom
          ((singularCohomologyULiftEquiv ℤ _ 2).symm ((cochainModelComparison ℤ _ 2).hom a)))
    exact Eq.refl _
  letI : IsProjective (Bl[X,I]).hom :=
    (blowup_projectivity I).2
  letI : CompactSpace (ComplexPoint Bl[X,I]) :=
    IsProjective.complexPoint_compactSpace (X := Bl[X,I])
  set Z := generalAnalyticLineBundle Bl[X,I]
    g.ordinaryCartier.toInvertibleSheaf.dual with hZdef
  letI : Z.IsContMDiff 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Bl[X,I]
      g.ordinaryCartier.toInvertibleSheaf.dual).1 h.ordinaryAmbientDimension
  letI : ∀ x, Module ℝ (Z.Fiber x) :=
    fun x => Module.restrictScalars ℝ ℂ (Z.Fiber x)
  letI : ∀ x, IsScalarTower ℝ ℂ (Z.Fiber x) :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
  have hc1 := complexLineBundleC1_eq_geometricEuler h.ordinaryAmbientDimension
    (ComplexPoint Bl[X,I]) Z.Fiber
  dsimp only [] at hc1
  have ha : algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
      g.ordinaryCartier.toInvertibleSheaf.dual =
      integralFirstChernClass h.ordinaryAmbientDimension (ComplexPoint Bl[X,I])
        Z.Fiber :=
    algebraicLineBundleFirstChernClass_eq_integralFirstChernClass Bl[X,I]
      h.ordinaryAmbientDimension g.ordinaryCartier.toInvertibleSheaf.dual
  have key : (singularCohomologyULiftEquiv ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2)
        (TauCeti.lineFirstChernClass ℂ Z.Fiber (Module.finrank_self ℂ)) =
      - (cochainModelComparison ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).hom
        (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
          g.ordinaryCartier.toInvertibleSheaf.dual) := by
    rw [ha, hc1, geometricLineEulerClass_def]
    exact (integralLineFirstChernClass_eq (ComplexPoint Bl[X,I]) ℂ Z.Fiber
      (Module.finrank_self ℂ)).symm.trans (neg_neg _).symm
  have hinner : TauCeti.lineFirstChernClass ℂ Z.Fiber (Module.finrank_self ℂ) =
      - (singularCohomologyULiftEquiv ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).symm
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2).hom
          (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
            g.ordinaryCartier.toInvertibleSheaf.dual)) := by
    exact (LinearEquiv.symm_apply_apply
        (singularCohomologyULiftEquiv ℤ (TopCat.of (ComplexPoint Bl[X,I])) 2)
        (TauCeti.lineFirstChernClass ℂ Z.Fiber (Module.finrank_self ℂ))).symm.trans
      ((congrArg (singularCohomologyULiftEquiv ℤ
          (TopCat.of (ComplexPoint Bl[X,I])) 2).symm key).trans
        (map_neg (singularCohomologyULiftEquiv ℤ
          (TopCat.of (ComplexPoint Bl[X,I])) 2).symm _))
  rw [masterExceptionalDivisorClass_eq, neg_eq_iff_eq_neg,
    algebraicLineBundleComplexFirstChern_eq,
    ← generalAnalyticLineBundle_eq, ← hZdef, hinner, htower]
  simp only [map_neg]
  exact map_neg _ _

end HodgeAtoms
