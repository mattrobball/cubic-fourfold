module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_sheaf_to_singular_cohomology_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import Other.AlgebraicGeometry.Hodge.Filtration
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_sheaf_to_singular_cohomology_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.cycle_class_type_pp
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
import Other.AlgebraicGeometry.SmoothProjectiveVariety

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

/-- The linear equivalence of an isomorphism of modules is evaluated by its forward map. -/
private theorem toLinearEquiv_eq_hom {M N : ModuleCat.{0} ℚ} (e : M ≅ N) (y : M) :
    e.toLinearEquiv y = e.hom.hom y := rfl

/-- The cohomological class of a rational surface cycle on a smooth projective complex fourfold,
read in constant-sheaf cohomology, is a Hodge class of codimension two. -/
theorem fourfoldSurfaceCycle_mem_hodgeClasses
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom] [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U]
    (a : TensorProduct ℤ ℚ (ChowGroup X.left 2)) :
    (fourfoldSheafToSingularCohomologyEquiv X 4).symm (projectiveCohomologicalClass X 4 2 a) ∈
      hodgeClasses ℚ X 2 := by
  let V : SmoothProjectiveComplexVariety :=
    { scheme := X.left
      structureMap := X.hom
      isIntegral := inferInstance
      smooth := inferInstance
      projective := inferInstance }
  have hOver : V.over = X := by
    refine CostructuredArrow.obj_ext V.over X (Over.mk_left X.hom) ?_
    exact (Category.id_comp X.hom).trans (Over.mk_hom X.hom).symm
  let CycleHodge (Y : Over (Spec (CommRingCat.of ℂ))) : Prop :=
    ∀ [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
      [IsLocallyNoetherian Y.left] [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
      [SmoothOfRelativeDimension 4 Y.hom] [T2Space (ComplexPoint Y)]
      [∀ U : TopologicalSpace.Opens (ComplexPoint Y), ParacompactSpace U]
      (z : TensorProduct ℤ ℚ (ChowGroup Y.left 2)),
      (rationalCohomologyLinearEquivSingularCohomology Y 4).symm
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ)
            (TopCat.of (ComplexPoint Y)))).hom.hom (projectiveCohomologicalClass Y 4 2 z)) ∈
        hodgeClasses ℚ Y 2
  have hBundled : CycleHodge V.over := by
    intro _ _ _ _ _ hDim _ _ z
    have hCycle := (@cycleClass_mem_hodgeClasses V 4 2 hDim).1
      (by decide : 0 ≤ (2 : ℤ) ∧ (2 : ℤ) ≤ 4)
    dsimp only at hCycle
    simp only [Nat.cast_ofNat, Int.reduceSub, Int.reduceToNat, Nat.reduceMul,
      eq_mp_eq_cast, cast_eq] at hCycle
    have hCycleZ := hCycle z
    with_reducible_and_instances exact hCycleZ
  have hX : CycleHodge X :=
    @Eq.mp (CycleHodge V.over) (CycleHodge X) (congrArg CycleHodge hOver) (@hBundled)
  have hz := hX a
  exact (congrArg (fun t => t ∈ hodgeClasses ℚ X 2)
    ((fourfoldSheafToSingularCohomologyEquiv_symm_apply X 4 _).trans
      (congrArg _ (toLinearEquiv_eq_hom _ _)))).mpr hz

end HodgeAtoms
