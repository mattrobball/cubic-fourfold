module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cech_first.api
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical

public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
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
theorem bigJFixed_first_descent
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
    let R := smoothPullbackToCotangentPullback hX hB hS pG pF P t.atlasLift
    let M := dmCotangentToCechComposite hX hB hS pG pF P
    ∀ (_ : IsIso R) (_ : IsIso M)
      (i : U ≅ (cechDerivedPullbackToDm hX hB pG).obj (DerivedCategory.Q.obj
        (cotangentCochainComplexOfSheafMap.{u+1} (Ringed (smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm)).structureMap))),
      i.hom ≫ descendFromCechPullback hX hB pG
        (cechCompositeCotangentMap
          (smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm)
          (presentationCechMap hX hB pG)) = d ≫ M →
      ∃ j : U ≅ t.pullback, j.hom ≫ t.first = d ∧
        j.hom ≫ eqToHom t.pullback_eq ≫ R = i.hom := by
  intro P R M hR hM i hs
  have ht := t.canonical
  unfold IsCanonicalCotangentTransitivity at ht
  have hfirst : (eqToHom t.pullback_eq.symm ≫ t.first) ≫ M =
      R ≫ descendFromCechPullback hX hB pG (cechCompositeCotangentMap
          (smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm)
          (presentationCechMap hX hB pG)) := ht.1
  refine ⟨i ≪≫ (asIso R).symm ≪≫ eqToIso t.pullback_eq.symm, ?_, ?_⟩
  · apply (cancel_mono M).mp
    dsimp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, eqToIso.hom]
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc (eqToHom t.pullback_eq.symm), hfirst,
      IsIso.inv_hom_id_assoc, hs]
  · simp

end HodgeAtoms
