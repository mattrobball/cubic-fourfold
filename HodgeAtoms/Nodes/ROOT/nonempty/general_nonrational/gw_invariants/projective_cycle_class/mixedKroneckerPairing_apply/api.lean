module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing

public section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

/-- Extend rational singular homology to `K`-coefficients along `ℚ → K`, as in
`mixedKroneckerPairing`. -/
noncomputable def rationalToKHomology (K : Type) [CommRing K] [Algebra ℚ K]
    (T : TopCat.{0}) (n : ℕ) :
    Homology ℚ T n ⟶ ModuleCat.restrictScalars (algebraMap ℚ K) |>.obj (Homology K T n) :=
  let F := ModuleCat.restrictScalars (algebraMap ℚ K)
  let coeff : ModuleCat.of ℚ ℚ ⟶ F.obj (ModuleCat.of K K) :=
    ModuleCat.semilinearMapAddEquiv (algebraMap ℚ K) _ _
      { toFun := algebraMap ℚ K
        map_add' := (algebraMap ℚ K).map_add
        map_smul' := (algebraMap ℚ K).map_mul }
  let chainMap : SingularChainComplex ℚ T ⟶
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (SingularChainComplex K T) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app (TopCat.toSSet.obj T) ≫
      (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K)).inv.app (TopCat.toSSet.obj T)
  HomologicalComplex.homologyMap chainMap n ≫
    (((SingularChainComplex K T).sc n).mapHomologyIso F).hom

/-- `mixedKroneckerPairing` evaluates singular cohomology after extending rational homology. -/
theorem mixedKroneckerPairing_apply (K : Type) [CommRing K] [Algebra ℚ K]
    (T : TopCat.{0}) (n : ℕ)
    (a : T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (z : Homology ℚ T n) :
    (mixedKroneckerPairing K T n a) z =
      (T.singularKronecker (R := ModuleCat.of K K) (M := ModuleCat.of K K) K n a).hom
        ((rationalToKHomology K T n).hom z) := by
  unfold mixedKroneckerPairing rationalToKHomology
  rfl

end HodgeAtoms
