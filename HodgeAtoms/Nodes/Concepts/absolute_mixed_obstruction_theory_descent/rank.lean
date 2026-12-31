module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.source
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.chart_frames
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.rank_inputs.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A presented comparison on the principal cover of a good pair
transfers the specified rank to each locally free term downstairs. -/
theorem goodPairPresentedRank
    {k : Type} [Field k] {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v dim)
    {X : StackInGroupoids.{0}} (p : StackInGroupoids.Hom (a.principalCover q).X X)
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford (a.principalCover q).X)
    (hZ : IsDeligneMumford (a.mixed q).X) :
    let Z := (a.mixed q).X
    let c := (a.principalProjection q).left
    ∀ (R : CochainComplex (DifferentialStackModules Z) ℤ)
      (A : CochainComplex (DifferentialStackModules X) ℤ)
      (j : (dmStackDerivedPullback c hZ hP).obj (DerivedCategory.Q.obj R) ≅
        (dmStackDerivedPullback p hX hP).obj (DerivedCategory.Q.obj A)),
    Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism c hZ hP)
      (inducedEtaleRingedToposMorphism p hX hP) R A j →
    ∀ (i : ℤ) (n : ℕ),
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))
        (R.X i) →
      EtaleModuleHasRank ((SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj (A.X i)) n →
      EtaleModuleHasRank ((SheafOfModules.restrictScalars (structureSheafComparison Z).inv).obj (R.X i)) n := by
  intro Z c R A j hj i n hR hA
  obtain ⟨W, l, het, hsur⟩ := goodPairLiftAtlas a q hZ
  apply etaleModuleHasRank_of_atlasPullback hZ hP c l het hsur (R.X i) hR n
  obtain ⟨e⟩ := Sheaf.IsPresentedPullbackIso.componentIso _ _ _ _ j hj i
  exact etaleModuleHasRank_of_iso
    ((SheafOfModules.restrictScalars (structureSheafComparison (a.principalCover q).X).inv).mapIso e.symm)
    (etaleModuleHasRank_modulePullback hX hP p (A.X i) n hA)

end HodgeAtoms.Stack
