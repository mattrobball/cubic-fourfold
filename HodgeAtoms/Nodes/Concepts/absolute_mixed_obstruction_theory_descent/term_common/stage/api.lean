module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison

open TauCeti.SheafOfModules (ringCatSheaf) in
/-- The source comparison, its compatibility with the obstruction arrow and its
two marked components, from the comparisons of a termwise stage. -/
theorem termwiseStageComparisons.elim
    {P Z : StackInGroupoids.{0}} (cover : StackInGroupoids.Hom P Z)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (p : StackInGroupoids.Hom P X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap cover p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P)
    (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {Y : StackOver S} {g : StackInGroupoids.Hom X.X Y.X}
    {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
    {m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase g act actY}
    {hY : IsAlgebraicStack Y.X} {hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X}
    {hFlat : Flat G.hom}
    (E : EquivariantPerfectObstructionTheory (X := X) (Y := Y) m hX hY hGX hGY hFlat)
    {W U : StackInGroupoids.{0}} (hB : IsAlgebraicStack W) (hU : IsAlgebraicStack U)
    (f : StackInGroupoids.Hom Z W) (u : StackInGroupoids.Hom P U)
    (b : StackInGroupoids.Hom U W) (t : StackInGroupoids.Hom U Y.X)
    (cell : (cover ≫ f : P.toSchPseudofunctor ⟶ W.toSchPseudofunctor) ≅ u ≫ b)
    (e : (p ≫ g : P.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ u ≫ t)
    (C : RelativeDmCotangentPresentation u)
    (N : AbsoluteMixedStageModel f hZ hB cover)
    (h : termwiseStageComparisons cover p act O hX hP hZ hGX E hB hU f u b t cell e C N)
    {goal : Prop}
    (H : ∀ (j : (dmStackDerivedPullback cover hZ hP).obj (DerivedCategory.Q.obj N.R) ≅
          (dmStackDerivedPullback p hX hP).obj E.E)
      (_ : N.w ≫ (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell N.A C).val =
          j.hom ≫ (dmStackDerivedPullback p hX hP).map E.underlying.morphism ≫
            (RelativeDmCotangentDescent hX hP hY hU g u p t e E.underlying.presentation C).val)
      (n : (dmModulePullback cover hZ hP).obj (N.R.X (-1)) ⟶
          (dmModulePullback p hX hP).obj E.underlying.twoTermPresentation.neg)
      (o : (dmModulePullback cover hZ hP).obj (N.R.X 0) ⟶
          (dmModulePullback p hX hP).obj E.underlying.twoTermPresentation.zero)
      (_ : IsPresentedWithComponents (inducedEtaleRingedToposMorphism cover hZ hP)
          (inducedEtaleRingedToposMorphism p hX hP) N.R E.underlying.resolution j n o)
      (_ : DmTorsorModuleMarking cover p act O hX hP hZ hGX n E.linearization.linNeg.lin)
      (_ : DmTorsorModuleMarking cover p act O hX hP hZ hGX o E.linearization.linZero.lin), goal) :
    goal := by
  obtain ⟨_, _, _, _, j, _, _, hw, n, o, hpc, hn, ho⟩ := h
  exact H j hw n o hpc hn ho

end HodgeAtoms
