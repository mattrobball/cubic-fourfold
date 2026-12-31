module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

public section

open AlgebraicGeometry CategoryTheory AlgebraicTopology Convexity

namespace HodgeAtoms

/-- The actual cohomology coefficient change sends a lifted cocycle to a class represented by a
cochain whose value on each simplex generator is the lifted cocycle's value read back in the
ground field. This uses `singularCochainULiftIso` from the coefficient-change API. -/
@[blueprint "actual_cohomology_ulift_cochain_representative"]
theorem actualComplexPointSingularCohomologyULiftIso_cochainRepresentative
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsProper Y.hom] [IsProjective Y.hom]
    [AlgebraicGeometry.Smooth Y.hom] (K : Type) [Field K] (n : ℕ) :
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let L := T.singularCochainComplex (ModuleCat.of K (ULift K)) K
      (ModuleCat.of K (ULift K))
    let L₀ := T.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)
    ∀ (u : L.cycles n),
      ∃ v : L₀.cycles n,
        (actualComplexPointSingularCohomologyULiftIso Y K n).hom.hom
            (L.homologyπ n u) = L₀.homologyπ n v ∧
        ∀ σ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), T),
          (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
              ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ) ≫
              (L₀.iCycles n v : ((TopCat.toSSet.obj T).chainComplex
                (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)).hom 1) =
            (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K (ULift K))
                ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ) ≫
                (L.iCycles n u : ((TopCat.toSSet.obj T).chainComplex
                  (ModuleCat.of K (ULift K))).X n ⟶ ModuleCat.of K (ULift K))).hom
                (ULift.up 1)).down := by
  classical
  intro T L L₀ u
  let E := (singularCochainULiftIso K T).1
  let v : L₀.cycles n := HomologicalComplex.cyclesMap E.hom n u
  have hE : actualComplexPointSingularCohomologyULiftIso Y K n =
      (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) n).mapIso E := by
    rfl
  refine ⟨v, ?_, ?_⟩
  · change (HomologicalComplex.homologyMap E.hom n) (L.homologyπ n u) =
      L₀.homologyπ n v
    have h := HomologicalComplex.homologyπ_naturality E.hom n
    have h' := congrArg (fun f : L.cycles n ⟶ L₀.homology n => f.hom u) h
    exact h'
  · intro σ
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    exact (singularCochainULiftIso K T).2 n (L.iCycles n u)
      ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)

end HodgeAtoms
