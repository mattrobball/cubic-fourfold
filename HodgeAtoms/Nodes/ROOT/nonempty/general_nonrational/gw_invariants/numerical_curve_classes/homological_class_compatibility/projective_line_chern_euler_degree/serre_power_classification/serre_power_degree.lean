module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists_public.projMvPolynomialOver

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The Euler-characteristic degree of the `n`-th power of `[O(1)]` on the complex projective
line is `n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_power_classification.serre_power_degree"]
theorem projectiveLineSerre_power_degree (n : ℤ) :
    let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
    letI : P.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      HodgeAtoms.projMvPolynomialOver ℂ 1
    LineBundleClass.eulerDegree ℂ
      (LineBundleClass.mk (projectiveLineSerreTwist 1) ^ n) = n := by
  dsimp only
  let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
  letI : P.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    HodgeAtoms.projMvPolynomialOver ℂ 1
  let e := HodgeAtoms.basisProjComparison ℂ (Fin 2 → ℂ) (Fin 2) (Pi.basisFun ℂ (Fin 2))
  let t : InvertibleSheaf (projectiveLine ℂ) :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 1,
      inferInstance⟩
  have ht : LineBundleClass.pullbackEquiv e (LineBundleClass.mk t) =
      LineBundleClass.mk (projectiveLineSerreTwist 1) := by
    rw [LineBundleClass.pullbackEquiv_apply, LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_mk_iff]
    exact HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.basisProjComparison_pullback_twistingSheaf
      (R := ℂ) (M := Fin 2 → ℂ) (ι := Fin 2) (Pi.basisFun ℂ (Fin 2)) 1
  have he : e.hom ≫ (projectiveLine ℂ ↘ AlgebraicGeometry.Spec (CommRingCat.of ℂ)) =
      P ↘ AlgebraicGeometry.Spec (CommRingCat.of ℂ) := by
    let O := relativeProjOverComplex (R := ℂ) (A := MvPolynomial (Fin 2) ℂ)
      (𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
    have hbase : O.hom = P ↘ AlgebraicGeometry.Spec (CommRingCat.of ℂ) := rfl
    have hinvRel : e.inv ≫ O.hom =
        projectiveLine ℂ ↘ AlgebraicGeometry.Spec (CommRingCat.of ℂ) := by
      letI : P.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) := ⟨O.hom⟩
      have hinv : e.inv.IsOver (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) := by
        simpa only [e] using
          HodgeAtoms.projMvPolynomialIsoProjSym_inv_isOver (k := ℂ) (n := 1)
      rcases hinv with ⟨hinv⟩
      exact hinv
    have hinv : e.inv ≫ (P ↘ AlgebraicGeometry.Spec (CommRingCat.of ℂ)) =
        projectiveLine ℂ ↘ AlgebraicGeometry.Spec (CommRingCat.of ℂ) := by
      simpa only [hbase] using hinvRel
    calc
      e.hom ≫ (projectiveLine ℂ ↘ AlgebraicGeometry.Spec (CommRingCat.of ℂ)) =
          e.hom ≫ (e.inv ≫ (P ↘ AlgebraicGeometry.Spec (CommRingCat.of ℂ))) := by
            rw [← hinv]
      _ = P ↘ AlgebraicGeometry.Spec (CommRingCat.of ℂ) := by simp
  letI : IsNoetherian (projectiveLine ℂ) :=
    isNoetherian_of_finiteType (projectiveLine ℂ ↘ AlgebraicGeometry.Spec (.of ℂ))
  letI : Fact (∀ x : projectiveLine ℂ, coheight x ≤ 1) :=
    ⟨Scheme.IsCurveOver.coheight_le_one (k := ℂ)⟩
  have hsource : LineBundleClass.eulerDegree ℂ (LineBundleClass.mk t ^ n) = n := by
    rw [LineBundleClass.eulerDegree_zpow, LineBundleClass.eulerDegree_mk]
    simpa [t] using projectiveLine.eulerDegree_twistingSheaf (k := ℂ) 1
  have hdegree := LineBundleClass.eulerDegree_pullback_of_isIso (k := ℂ) e.hom he
    (LineBundleClass.mk t ^ n)
  rw [← LineBundleClass.pullbackEquiv_apply, map_zpow, ht] at hdegree
  exact hdegree.trans hsource

end HodgeAtoms

end
