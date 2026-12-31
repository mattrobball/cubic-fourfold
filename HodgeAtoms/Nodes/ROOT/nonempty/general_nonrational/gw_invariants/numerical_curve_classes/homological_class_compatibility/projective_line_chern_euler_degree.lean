module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_zpow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_power_classification
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists_public.projMvPolynomialOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- On the complex projective line, the integral first Chern class of every algebraic line
bundle evaluates on the complex-oriented fundamental class as its Euler-characteristic degree
`χ(L) - χ(𝒪)`. The fundamental class is the unique class characterized by the local classes of
the complex-oriented charts. This includes every Serre twist `O(d)`; the case `d = 1` fixes the
sign using the exponential-sequence convention and complex orientation. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree"]
theorem projectiveLineChernEulerDegree :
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
      HodgeAtoms.projMvPolynomialOver ℂ 1
    let O (d : ℤ) : TauCeti.AlgebraicGeometry.InvertibleSheaf P :=
      HodgeAtoms.projectiveLineSerreTwist d
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf P),
      (X.integralKronecker 2
      ((X.integralCohomologyEquiv 2).symm
        ((HodgeAtoms.cochainModelComparison ℤ X 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass Y 1
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj L)))))
      (HodgeAtoms.IntegralKronecker.homologyComparison X 2 fundamental) =
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L) ∧
    (X.integralKronecker 2
      ((X.integralCohomologyEquiv 2).symm
        ((HodgeAtoms.cochainModelComparison ℤ X 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass Y 1
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj (O 1))))))
      (HodgeAtoms.IntegralKronecker.homologyComparison X 2 fundamental) = 1 ∧
    ∀ d : ℤ,
      (X.integralKronecker 2
      ((X.integralCohomologyEquiv 2).symm
        ((HodgeAtoms.cochainModelComparison ℤ X 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass Y 1
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj (O d))))))
      (HodgeAtoms.IntegralKronecker.homologyComparison X 2 fundamental) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ (O d) := by
  intro S Y X fundamental R a P hR t h h' e O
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
    HodgeAtoms.projMvPolynomialOver ℂ 1
  have hone : (X.integralKronecker 2
      ((X.integralCohomologyEquiv 2).symm
        ((HodgeAtoms.cochainModelComparison ℤ X 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass Y 1
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj (O 1))))))
      (HodgeAtoms.IntegralKronecker.homologyComparison X 2 fundamental) = 1 :=
    projectiveLineSerreOneChernPairing
  have hclass : ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf P,
      TauCeti.AlgebraicGeometry.LineBundleClass.mk L =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk (O 1) ^
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L :=
    projectiveLineSerre_power_classification
  have key : ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf P,
      (X.integralKronecker 2
      ((X.integralCohomologyEquiv 2).symm
        ((HodgeAtoms.cochainModelComparison ℤ X 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass Y 1
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj L)))))
      (HodgeAtoms.IntegralKronecker.homologyComparison X 2 fundamental) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L := by
    intro L
    have hmk : TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj L) =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj (O 1)) ^
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L := by
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk, hclass L,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_zpow]
    simp [algebraicLineBundleFirstChernClass_of_mk_eq_zpow Y 1 _ _ _ hmk, map_zsmul, hone]
  exact ⟨key, hone, fun d => key (O d)⟩



end HodgeAtoms

end
