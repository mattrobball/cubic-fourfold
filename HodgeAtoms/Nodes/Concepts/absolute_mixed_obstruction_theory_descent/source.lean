module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.descent
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.EquivariantPerfectObstructionTheory
import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.postchain.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The descended linearized source is presented on the principal cover
by the original resolution of the obstruction theory, with its given marking. -/
theorem goodPairObstructionSource
    {k : Type} [Field k] {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap (a.principalProjection q).left p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford (a.principalCover q).X)
    (hZ : IsDeligneMumford (a.mixed q).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hO : dmTorsorActionTriple (a.principalProjection q).left p act O)
    {Y : StackOver S} {f : StackInGroupoids.Hom X.X Y.X}
    {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
    {m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f act actY}
    {hY : IsAlgebraicStack Y.X} {hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X}
    {hFlat : Flat G.hom}
    (E : EquivariantPerfectObstructionTheory (X := X) (Y := Y) m hX hY hGX hGY hFlat) :
    let Z := (a.mixed q).X
    let c := (a.principalProjection q).left
    ∃ R : CochainComplex (DifferentialStackModules Z) ℤ,
      R.IsStrictlyGE (-1) ∧ R.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X 0) ∧
      ∃ j : (dmStackDerivedPullback c hZ hP).obj (DerivedCategory.Q.obj R) ≅
          (dmStackDerivedPullback p hX hP).obj (DerivedCategory.Q.obj E.underlying.resolution),
        Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism c hZ hP)
          (inducedEtaleRingedToposMorphism p hX hP) R E.underlying.resolution j ∧
        DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX
          E.linearization.hTriple j E.sourceDescent := by
  intro Z c
  obtain ⟨R, lo, hi, neg, zero, j, hj, hm⟩ :=
    goodPairTwoTermDescent q a p act O hX hP hZ hGX hO _ E.underlying.twoTermPresentation
      E.linearization E.sourceDescent E.presentationSquare
  refine ⟨R, lo, hi, neg, zero, j ≪≫
    (dmStackDerivedPullback p hX hP).mapIso E.underlying.twoTermPresentation.iso, ?_, hm⟩
  obtain ⟨θ, hθ, _⟩ := twoTermPresentation_iso E.underlying
  rw [hθ]
  exact Sheaf.IsPresentedPullbackIso.postcompose _ _ _ _ _ j hj θ

end HodgeAtoms
