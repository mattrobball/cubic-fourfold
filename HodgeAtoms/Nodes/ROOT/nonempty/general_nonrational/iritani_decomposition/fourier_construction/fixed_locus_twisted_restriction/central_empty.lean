module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_betti.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.api
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry Opposite
namespace HodgeAtoms
open Stack QRR

/-- Test the marked stack itself for emptiness, irrespective of whether the
degree has representatives at other marking counts. -/
theorem bigJFixed_central_empty (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint F.over)) :
    let M := stableMapDMRealization F n β
    (∃ x : M.X.toSchPseudofunctor.CoGrothendieck, Nonempty x.base) ∨
    ((∀ i (y : rationalChowGroup M.X i), y = 0) ∧
     (∀ a b, eulerTwistedCorrelatorFixedClass F hw V n β a b = 0)) := by
  intro M
  by_cases h : Nonempty (GeometricPoint M.X)
  · obtain ⟨gp⟩ := h
    let := gp.instField
    let S := Spec (CommRingCat.of gp.K)
    let y : M.X.toSchPseudofunctor.obj ⟨op S⟩ :=
      (gp.point.app ⟨op S⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op S)).symm (𝟙 S))
    exact Or.inl ⟨⟨S,y⟩,inferInstanceAs (Nonempty S)⟩
  have hem := stackPoints_isEmpty_of_not_nonempty_geometricPoint M.X h
  refine Or.inr ⟨fun i y => (rationalChowGroup_subsingleton_of_isEmpty M.X i).elim _ _,?_⟩
  intro a b
  refine (bigJFixed_central_betti F hw V n β a b).symm.trans ?_
  simp only [fun j => qrrTwistedEvaluationCycle_eq_zero_of_isEmpty F W hw V n β b j hem,
    map_zero, smul_zero, Finset.sum_const_zero]
  obtain ⟨L,hL⟩ := bigJFixed_component_linear (TopCat.of (ComplexPoint (schemePower F.over n)))
    (List.ofFn fun i => Polynomial.C
      (ordinaryCohomologyPullback ℂ (schemePowerProjTop F.over n i).hom (a i))).prod
  exact (hL 0).symm.trans (map_zero L)
end HodgeAtoms
