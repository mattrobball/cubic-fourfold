module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_chart_fundamental_class.api
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.point_integral.projective_zero_unit_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.projective_line_chart_local_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.integral_kronecker_rational_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.DifferentialObject
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.Data.FinEnum.Option
public import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Nat.Upto
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.Order.Category.OmegaCompletePartialOrder
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Topology.List
import Mathlib.Topology.Order.Separable

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- On the complex projective line, the integral first Chern class of the Serre twist `O(1)`
evaluates to `+1` on the complex-oriented fundamental class. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing"]
theorem projectiveLineSerreOneChernPairing :
    let S := AlgebraicGeometry.Spec (CommRingCat.of ℂ)
    let Y : CategoryTheory.Over S :=
      CategoryTheory.Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    letI : SmoothOfRelativeDimension 1 Y.hom :=
      HodgeAtoms.projective_space_smooth_relative_dimension 1
    letI : IsProjective Y.hom :=
      ⟨⟨{
        ambientDimension := 1
        immersion := 𝟙 Y.left
        immersion_toBase := Category.id_comp _
      }⟩⟩
    letI : ConnectedSpace Y.left := HodgeAtoms.projective_line_connected
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let fundamental : AlgebraicTopology.Singular.IntegralSingularHomology 2 X :=
      (HodgeAtoms.IntegralKronecker.homologyComparison X 2).symm
        (Classical.choose (HodgeAtoms.integral_complex_fundamental_class 1 Y))
    let R := ULift.{0, 0} ℤ
    let a : R →+* ℂ :=
      RingHom.comp (Int.castRingHom ℂ) (ULift.ringEquiv.toRingHom)
    let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
    let hR : CategoryTheory.Limits.IsTerminal (AlgebraicGeometry.Spec (.of R)) :=
      specULiftZIsTerminal
    let t : AlgebraicGeometry.Spec (.of R) ≅ ⊤_ AlgebraicGeometry.Scheme :=
      hR.uniqueUpToIso CategoryTheory.Limits.terminalIsTerminal
    let h := @Proj.isPullback_projMap (Fin 2) R _ ℂ _ a.toAlgebra
    let h' := h.of_iso
      (P' := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ))
      (X' := AlgebraicGeometry.Spec (.of ℂ))
      (Y' := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R))
      (Z' := ⊤_ AlgebraicGeometry.Scheme)
      (fst' := Proj.projToSpec (Fin 2) ℂ)
      (snd' := @Proj.projMap (Fin 2) R _ ℂ _ a.toAlgebra)
      (f' := CategoryTheory.Limits.terminal.from (AlgebraicGeometry.Spec (.of ℂ)))
      (g' := CategoryTheory.Limits.terminal.from
        (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R)))
      (Iso.refl (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)))
      (Iso.refl (AlgebraicGeometry.Spec (.of ℂ)))
      (Iso.refl (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R))) t
      (by simp) (by simp) (by exact Subsingleton.elim _ _) (by exact Subsingleton.elim _ _)
    let e : P ≅ Y.left := h'.isoPullback
    letI : P.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      ⟨Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≫
        (Scheme.Spec.mapIso
          (ProjectiveSpace.degreeZeroEquiv (Fin 2) ℂ).toCommRingCatIso.op).symm.hom⟩
    (X.integralKronecker 2
      ((X.integralCohomologyEquiv 2).symm
        ((cochainModelComparison ℤ X 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass Y 1
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj
              (HodgeAtoms.projectiveLineSerreTwist 1))))))
      (IntegralKronecker.homologyComparison X 2 fundamental) = 1 := by
  intro S Y X fundamental R a P hR t h h' e
  let _ : SmoothOfRelativeDimension 1 Y.hom :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  let _ : IsProjective Y.hom :=
    ⟨⟨{
      ambientDimension := 1
      immersion := 𝟙 Y.left
      immersion_toBase := Category.id_comp _
    }⟩⟩
  let _ : ConnectedSpace Y.left := HodgeAtoms.projective_line_connected
  let _ : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable Y
  let _ : P.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    ⟨Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≫
      (Scheme.Spec.mapIso
        (ProjectiveSpace.degreeZeroEquiv (Fin 2) ℂ).toCommRingCatIso.op).symm.hom⟩
  let A := MvPolynomial.homogeneousSubmodule (Fin 2) R
  let p : Y.left ⟶ Proj A :=
    Limits.pullback.snd (Limits.terminal.from S) (Limits.terminal.from (Proj A))
  let F := Proj.twistingSheaf A 1
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (fun i : Fin 2 => MvPolynomial.X i)
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X (R := R) i))
      (ComplexProjectiveSpace.iSup_coordinateBasicOpen_eq_top 1) 1
  let N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left :=
    ⟨(Scheme.Modules.pullback p).obj F,
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback p F⟩
  let L := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj
    (projectiveLineSerreTwist 1)
  have he : e.hom ≫ p = @Proj.projMap (Fin 2) R _ ℂ _ a.toAlgebra :=
    h'.isoPullback_hom_snd
  have hinv : e.inv ≫ @Proj.projMap (Fin 2) R _ ℂ _ a.toAlgebra = p := by
    rw [← he, Iso.inv_hom_id_assoc]
  let isoTwist : (Scheme.Modules.pullback (@Proj.projMap (Fin 2) R _ ℂ _ a.toAlgebra)).obj F ≅
      (projectiveLineSerreTwist 1).obj :=
    Proj.pullbackTwistingSheafIso
      (@Proj.gradedMap (Fin 2) R _ ℂ _ a.toAlgebra)
      (@Proj.irrelevant_le_map_gradedMap (Fin 2) R _ ℂ _ a.toAlgebra)
      (fun i : Fin 2 => MvPolynomial.X i)
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X (R := R) i))
      (ComplexProjectiveSpace.iSup_coordinateBasicOpen_eq_top 1) 1
  let isoModules : L.obj ≅ N.obj :=
    (Scheme.Modules.pullback e.inv).mapIso isoTwist.symm ≪≫
      (Scheme.Modules.pullbackComp e.inv (@Proj.projMap (Fin 2) R _ ℂ _ a.toAlgebra)).app F ≪≫
      (Scheme.Modules.pullbackCongr hinv).app F
  let isoLine : L ≅ N := ObjectProperty.isoMk _ isoModules
  have hChern : algebraicLineBundleFirstChernClass Y 1 L =
      algebraicLineBundleFirstChernClass Y 1 N :=
    algebraicLineBundleFirstChernClass_eq_of_iso Y 1 isoLine
  have hPair : (X.integralKronecker 2
      ((X.integralCohomologyEquiv 2).symm
        ((cochainModelComparison ℤ X 2).hom
          (algebraicLineBundleFirstChernClass Y 1 L))))
      (IntegralKronecker.homologyComparison X 2 fundamental) =
      (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom
        (algebraicLineBundleFirstChernClass Y 1 N))).hom
          (IntegralKronecker.homologyComparison X 2 fundamental) := by
    rw [hChern]
    exact IntegralKronecker.pairing_eq_singularKronecker X 2 _ fundamental
  change (X.integralKronecker 2
      ((X.integralCohomologyEquiv 2).symm
        ((cochainModelComparison ℤ X 2).hom
          (algebraicLineBundleFirstChernClass Y 1 L))))
      (IntegralKronecker.homologyComparison X 2 fundamental) = 1
  rw [hPair]
  let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
  let pToCP : TopCat.of (Projectivization ℂ (Fin 2 → ℂ)) ⟶ X :=
    TopCat.ofHom ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
      ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 1)⟩
  let c := ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Z).map pToCP).hom
    (projectiveChartFundamentalClass 1))
  have hc : (TauCeti.uliftIntHomologyIso X 2).hom c =
      IntegralKronecker.homologyComparison X 2 fundamental := by
    have hf := integral_complex_fundamental_class 1 Y
    change (TauCeti.uliftIntHomologyIso X 2).hom c =
      IntegralKronecker.homologyComparison X 2
        ((IntegralKronecker.homologyComparison X 2).symm (Classical.choose hf))
    rw [AddEquiv.apply_symm_apply]
    apply (Classical.choose_spec hf).2
    have hline : projectiveChartFundamentalClass 1 = -projectiveComplexFundamentalClass 1 := by
      rw [projectiveChartFundamentalClass_def, pow_one]
      exact neg_one_zsmul (projectiveComplexFundamentalClass 1)
    let push := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Z).map pToCP).hom
    have hpush : c = -(push (projectiveComplexFundamentalClass 1)) :=
      (congrArg push hline).trans (map_neg push _)
    have hlocal : (TauCeti.uliftIntHomologyIso X 2).hom c =
        -((TauCeti.uliftIntHomologyIso X 2).hom (push (projectiveComplexFundamentalClass 1))) := by
      rw [hpush]
      exact map_neg (TauCeti.uliftIntHomologyIso X 2).hom.hom
        (push (projectiveComplexFundamentalClass 1))
    rw [hlocal]
    exact projectiveLineChartLocalImages
  let _ : Linear ℚ (ModuleCat ℚ) := ModuleCat.Algebra.instLinear
  let Q := ModuleCat.of ℚ ℚ
  have projectUnit {U V : TopCat.{0}} {j : U ⟶ V}
      {α : V.singularCohomology Q ℚ Q 2}
      {x : ((singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj Q).obj V}
      {y : ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj Q).obj U}
      (hProj : (V.singularKronecker ℚ 2
        (V.singularCup ℚ (λ_ Q).inv (λ_ Q).hom 2 0 2 rfl α
          (V.singularCohomologyZeroOne (k := ℚ)))).hom x =
        (U.singularKronecker ℚ 0
          (TopCat.singularCohomologyMap j 0 (V.singularCohomologyZeroOne (k := ℚ)))).hom y) :
      (V.singularKronecker ℚ 2 α).hom x =
        (U.singularKronecker ℚ 0 ((U.singularCochainComplex Q ℚ Q).homologyπ 0
          (U.constSingularCocycle ℚ (𝟙 Q)))).hom y := by
    have hCup := TopCat.singularCup_singularCohomologyZeroOne_right V rfl α
    have hMap := (TauCeti.singularCohomologyMap_singularCohomologyZeroOne
      (k := ℚ) j).trans (TopCat.singularCohomologyZeroOne_def U)
    exact (congrArg (fun b => (V.singularKronecker (R := Q) (M := Q) ℚ 2 b).hom x) hCup).symm.trans
      (hProj.trans (congrArg (fun b => (U.singularKronecker (R := Q) (M := Q) ℚ 0 b).hom y) hMap))
  have hProjection := projectUnit
    ((projectiveHyperplaneIntegral 0).1 (X.singularCohomologyZeroOne (k := ℚ)))
  have hRat := integralKronecker_rationalCoefficients X 2
    ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass Y 1 N)) c
  rw [hc] at hRat
  apply Int.cast_injective (α := ℚ)
  have hpoint : projectiveChartFundamentalClass 0 = projectiveComplexFundamentalClass 0 := by
    rw [projectiveChartFundamentalClass_def, pow_zero]
    exact one_smul ℤ _
  refine (hRat.trans hProjection).trans ?_
  simpa only [Int.cast_one, hpoint] using projective_zero_unit_integral

end HodgeAtoms

end
