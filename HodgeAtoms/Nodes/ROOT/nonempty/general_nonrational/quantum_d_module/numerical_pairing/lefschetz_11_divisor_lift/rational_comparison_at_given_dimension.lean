module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SupportedInjectiveModel

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance 2000] AlgebraicGeometry.ComplexPoint.complexHasExt

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- The chosen rational comparison takes integral singular classes to the coefficient
images of their constant-sheaf comparisons in any supplied relative dimension. -/
@[blueprint "rational_comparison_at_given_dimension"]
theorem rationalComparison_atGivenDimension
    (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [IsIntegral Y.left] [Smooth Y.hom] [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)] (k : ℕ)
    (x : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) k) :
    let T := TopCat.of (ComplexPoint Y)
    let eQ := Classical.choose (rationalSheafSingularCoefficientCompatibility Y d k)
    eQ.symm ((integralCoefficientMap T k).hom ((cochainModelComparison ℤ T k).hom x)) =
      Sheaf.H.map.{0} ((TopCat.Sheaf.constantFunctor T).map
        (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) k
        (SheafSingular.singularToConstantSheafCohomology d (ComplexPoint Y) k x) := by
  dsimp only
  let T := TopCat.of (ComplexPoint Y)
  let cQ := rationalSheafSingularCoefficientCompatibility Y d k
  let eQ := Classical.choose cQ
  let rat := (TopCat.Sheaf.constantFunctor T).map
    (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)
  let dimensionExists := existsSmoothRelativeDimension Y
  let m := Classical.choose dimensionExists
  haveI : SmoothOfRelativeDimension m Y.hom := Classical.choice (Classical.choose_spec dimensionExists)
  have hm : m = d := (SmoothOfRelativeDimension.dim_eq (f := Y.hom) m).symm.trans
    (SmoothOfRelativeDimension.dim_eq (f := Y.hom) d)
  have hdim (r : ℕ) [SmoothOfRelativeDimension r Y.hom] (hr : r = d) :
      SheafSingular.singularToConstantSheafCohomology r (ComplexPoint Y) k x =
        SheafSingular.singularToConstantSheafCohomology d (ComplexPoint Y) k x := by
    subst r
    rfl
  let z := SheafSingular.singularToConstantSheafCohomology m (ComplexPoint Y) k x
  have hchg : Abelian.Ext.chgUniv.{0} z = z := by
    letI := HasDerivedCategory.standard (TopCat.Sheaf AddCommGrpCat.{0} T)
    exact Abelian.Ext.homEquiv.injective (Abelian.Ext.homEquiv_chgUniv z)
  have hc := (Classical.choose_spec cQ).1 x
  change eQ (Sheaf.H.map rat k (Abelian.Ext.chgUniv.{0} z)) =
    ((integralCoefficientMap T k).hom ((cochainModelComparison ℤ T k).hom x)) at hc
  change eQ.symm _ = Sheaf.H.map rat k _
  exact eQ.injective ((eQ.apply_symm_apply _).trans
    (hc.symm.trans (congrArg (fun a => eQ (Sheaf.H.map rat k a))
      (hchg.trans (hdim m hm)))))

end HodgeAtoms
