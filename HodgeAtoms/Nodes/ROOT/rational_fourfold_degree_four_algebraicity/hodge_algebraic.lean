module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.Topology.Sheaves.Flasque.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- Every rational degree-four Hodge class on the smooth projective complex fourfold `X` lies in
the image of the rational cycle-class map from `CH₂(X)_ℚ`, read through the sheaf-to-singular
comparison. -/
@[blueprint "fourfold_hodge_algebraic"]
def FourfoldHodgeAlgebraic
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType X.hom]
    [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
    [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U] : Prop :=
  letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
  letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  let T := TopCat.of (ComplexPoint X)
  let cochainComparison := Classical.choose (betti_hc_cochain_comparison ℚ)
  let cohomologyComparison :=
    (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
      (cochainComparison T)
  let e := (rationalCohomologyLinearEquivSingularCohomology X 4).trans
    cohomologyComparison.toLinearEquiv.symm
  (hodgeClasses ℚ X 2).map e.toLinearMap ≤
    LinearMap.range (projectiveCohomologicalClass X 4 2)

end HodgeAtoms
