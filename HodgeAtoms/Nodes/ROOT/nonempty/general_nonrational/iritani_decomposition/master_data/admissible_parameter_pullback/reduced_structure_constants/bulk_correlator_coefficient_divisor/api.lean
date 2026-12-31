module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
public import Mathlib.Topology.Category.TopCat.Basic
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex

public section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped Simplicial

namespace HodgeAtoms

/-- `rationalToKHomology` is given by the explicit chain map from the definition. -/
theorem rationalToKHomology_eq_chainMap
    (K : Type) [CommRing K] [Algebra ℚ K] (T : TopCat.{0}) (n : ℕ) :
    rationalToKHomology K T n =
      let F := ModuleCat.restrictScalars (algebraMap ℚ K)
      let coeff : ModuleCat.of ℚ ℚ ⟶ F.obj (ModuleCat.of K K) :=
        ModuleCat.semilinearMapAddEquiv (algebraMap ℚ K) _ _
          { toFun := algebraMap ℚ K
            map_add' := (algebraMap ℚ K).map_add
            map_smul' := (algebraMap ℚ K).map_mul }
      let chainMap : SingularChainComplex ℚ T ⟶
          (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (SingularChainComplex K T) :=
        ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app (TopCat.toSSet.obj T) ≫
          (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K)).inv.app
            (TopCat.toSSet.obj T)
      HomologicalComplex.homologyMap chainMap n ≫
        (((SingularChainComplex K T).sc n).mapHomologyIso F).hom := by
  rfl

end HodgeAtoms
