module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cech_first.api
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smooth_projection
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_descent
public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Sheaf DerivedCategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Identify the first map of evaluation transitivity from the comparison
on the total site. Both correction maps are retained in the identification. -/
theorem bigJFixed_first_low
    {X B S : StackInGroupoids.{u}}
    {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (pG : RelativeDmCotangentPresentation g)
    (pF : RelativeDmCotangentPresentation (g.vcomp h))
    (t : StackCotangentTransitivityForComposite g h hX hB hS pG pF)
    {U : DerivedCategory (SheafOfModules.{u+1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))}
    (d : U ⟶ pF.cotangentObject hX hS) :
    let P := t.chartComparison
    let M := dmCotangentToCechComposite hX hB hS pG pF P
    let a := smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm
    (IsIso M → ∃ i : U ⟶ (cechDerivedPullbackToDm hX hB pG).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u+1} (Ringed a).structureMap)),
      i ≫ descendFromCechPullback hX hB pG (cechCompositeCotangentMap a
        (presentationCechMap hX hB pG)) = d ≫ M ∧
      IsIso ((homologyFunctor _ 0).map i) ∧ Epi ((homologyFunctor _ (-1)).map i)) →
      ∃ j : U ⟶ t.pullback, j ≫ t.first = d ∧ IsIso ((homologyFunctor _ 0).map j) ∧
        Epi ((homologyFunctor _ (-1)).map j) := by
  intro P M a factor
  let R := smoothPullbackToCotangentPullback hX hB hS pG pF P t.atlasLift
  have hR : IsIso R := smoothPullbackToCotangentPullback_isIso hX hB hS pG pF P t.atlasLift
  have hM : IsIso M := dmCotangentToCechComposite_isIso hX hB hS pG pF P t.atlasLift
  obtain ⟨i,hs,hi,he⟩ := factor hM
  have ht := t.canonical
  unfold IsCanonicalCotangentTransitivity at ht
  have hfirst : (eqToHom t.pullback_eq.symm ≫ t.first) ≫ M =
      R ≫ descendFromCechPullback hX hB pG (cechCompositeCotangentMap
          (smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm)
          (presentationCechMap hX hB pG)) := ht.1
  refine ⟨i ≫ inv R ≫ eqToHom t.pullback_eq.symm, ?_, ?_, ?_⟩
  · apply (cancel_mono M).mp
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc (eqToHom t.pullback_eq.symm), hfirst,
      IsIso.inv_hom_id_assoc, hs]
  · simp only [CategoryTheory.Functor.map_comp]
    infer_instance
  · simp only [CategoryTheory.Functor.map_comp]
    infer_instance

end HodgeAtoms
