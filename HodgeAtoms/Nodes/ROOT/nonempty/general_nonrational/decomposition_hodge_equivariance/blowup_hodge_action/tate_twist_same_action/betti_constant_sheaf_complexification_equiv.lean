module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
public import Mathlib.Algebra.Module.LinearMap.Rat
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
import TauCeti.Geometry.Manifold.Complex.Analytic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility

set_option maxRecDepth 4096

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open scoped TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- For a smooth projective integral scheme over `Spec ℂ`, scalar extension of rational
constant-sheaf cohomology identifies with complex constant-sheaf cohomology. -/
@[blueprint "betti_constant_sheaf_complexification_equiv"]
theorem betti_constant_sheaf_complexification_equiv
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    letI : Module ℚ (H^n(X; ℂ)) := Module.compHom _ (algebraMap ℚ ℂ)
    let g : H^n(X; ℚ) →+ H^n(X; ℂ) :=
      (hypercohomologyAddEquivConstantCohomology ℂ X n).toAddMonoidHom.comp
        (fieldToComplexCohomology ℚ X n)
    let j : H^n(X; ℚ) →ₗ[ℚ] H^n(X; ℂ) := g.toRatLinearMap
    Function.Bijective (j.liftBaseChange ℂ) := by
  letI : Module ℚ (H^n(X; ℂ)) := Module.compHom _ (algebraMap ℚ ℂ)
  let g : H^n(X; ℚ) →+ H^n(X; ℂ) :=
    (hypercohomologyAddEquivConstantCohomology ℂ X n).toAddMonoidHom.comp
      (fieldToComplexCohomology ℚ X n)
  let j : H^n(X; ℚ) →ₗ[ℚ] H^n(X; ℂ) := g.toRatLinearMap
  have hj : Function.Injective j := by
    change Function.Injective g
    dsimp [g, AddMonoidHom.comp_apply]
    exact (hypercohomologyAddEquivConstantCohomology ℂ X n).injective.comp
      (fieldToComplexCohomology_injective ℚ X n)
  haveI : T2Space (ComplexPoint X) := IsProjective.complexPoint_t2Space
  haveI : ∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U :=
    ComplexPoint.openParacompactSpace X
  have hq : Nonempty (H^n(X; ℚ) ≃ₗ[ℚ]
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) n) :=
    ⟨rationalCohomologyLinearEquivSingularCohomology X n⟩
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension X.hom
  letI : SmoothOfRelativeDimension d X.hom := hd
  let I : ModelWithCorners ℝ (Fin d → ℂ) (Fin d → ℂ) :=
    modelWithCornersSelf ℝ (Fin d → ℂ)
  haveI : IsManifold I ⊤ (ComplexPoint X) := by
    have hmanC : IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) ⊤ (ComplexPoint X) :=
      ComplexPoint.isManifold_omega X d
    exact IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hmanC
  have hfinite := fun k : ℕ =>
    finiteDimensional_singularHomology_of_compactManifold I k (ComplexPoint X)
  have hcomparison :=
    finiteComparison_rationalToComplexCoefficients (TopCat.of (ComplexPoint X)) hfinite n
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let eULiftQ :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℚ T).1).toLinearEquiv
  let eQ := (rationalCohomologyLinearEquivSingularCohomology X n).trans
    ((cochainModelComparison ℚ T n).toLinearEquiv.trans eULiftQ.symm)
  let eC := complexConstantSheafSingularCohomologyEquiv X n
  let jTau := ((rationalToComplexBettiCoefficients T).1.2.1 n).hom
  have hcompat := rationalToComplexSheafCoefficientCompatibility X n
  let eBeta := Classical.choose hcomparison.1
  let e : ℂ ⊗[ℚ] H^n(X; ℚ) ≃ₗ[ℂ] H^n(X; ℂ) :=
    (eQ.baseChange ℚ ℂ _ _).trans (eBeta.trans eC.symm)
  have heBeta' : eBeta.toLinearMap = jTau.liftBaseChange ℂ :=
    Classical.choose_spec hcomparison.1
  have hbij : Function.Bijective (j.liftBaseChange ℂ) := by
    have he : e.toLinearMap = j.liftBaseChange ℂ := by
      apply LinearMap.ext
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul z x =>
        apply eC.injective
        dsimp only [e, LinearEquiv.trans_apply]
        change eC (eC.symm (eBeta
          (eQ.baseChange ℚ ℂ _ _ (z ⊗ₜ[ℚ] x)))) =
          eC ((j.liftBaseChange ℂ) (z ⊗ₜ[ℚ] x))
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul]
        change eBeta.toLinearMap (z ⊗ₜ[ℚ] eQ x) =
          eC ((j.liftBaseChange ℂ) (z ⊗ₜ[ℚ] x))
        rw [heBeta']
        change z • jTau (eQ x) = eC (z • j x)
        rw [map_smul, ← hcompat x]
        rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    exact he.symm ▸ e.bijective
  exact hbij

end HodgeAtoms.TwistInvariance

end
