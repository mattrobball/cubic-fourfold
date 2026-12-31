module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.model
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false

open TauCeti.SheafOfModules (ringCatSheaf)

/-- A marked resolution and compatible cotangent comparisons determine a stage
arrow. Any property of the presented source isomorphism is retained. -/
theorem mixedStageOfComparisons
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
    (A : RelativeDmCotangentPresentation f) (C : RelativeDmCotangentPresentation u)
    (J : ∀ R : CochainComplex (DifferentialStackModules Z) ℤ,
      ((dmStackDerivedPullback cover hZ hP).obj (DerivedCategory.Q.obj R) ≅
        (dmStackDerivedPullback p hX hP).obj E.E) → Prop)
    (R : CochainComplex (DifferentialStackModules Z) ℤ)
    (lo : R.IsStrictlyGE (-1))
    (hi : R.IsStrictlyLE 0)
    (neg : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X (-1)))
    (zero : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X 0))
    (j : (dmStackDerivedPullback cover hZ hP).obj (DerivedCategory.Q.obj R) ≅
          (dmStackDerivedPullback p hX hP).obj E.E)
    (hj : Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism cover hZ hP)
          (inducedEtaleRingedToposMorphism p hX hP) R E.underlying.resolution j)
    (hm : DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX
          E.linearization.hTriple j E.sourceDescent)
    (terms : J R j) :
      let Zcot := (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell
        A C).val
      let Xcot := (RelativeDmCotangentDescent hX hP hY hU g u p t e E.underlying.presentation C).val
      ∀ (iZ : IsIso Zcot) (iX : IsIso Xcot) (B : RelativeDmCotangentPresentation m.onProduct),
      DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX E.linearization.hTriple
        (@asIso _ _ _ _ Zcot iZ ≪≫ (@asIso _ _ _ _ Xcot iX).symm)
        (dmCotangentActionDescent m hX hY hGX hGY E.underlying.presentation B
          hFlat E.linearization.hTriple) →
      ∃ N : AbsoluteMixedStageModel f hZ hB cover,
      let hP := N.hP
      let Zcot := (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell
        N.A C).val
      let Xcot := (RelativeDmCotangentDescent hX hP hY hU g u p t e E.underlying.presentation C).val
      ∃ (iZ : IsIso Zcot) (iX : IsIso Xcot) (B : RelativeDmCotangentPresentation m.onProduct),
      DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX E.linearization.hTriple
        (@asIso _ _ _ _ Zcot iZ ≪≫ (@asIso _ _ _ _ Xcot iX).symm)
        (dmCotangentActionDescent m hX hY hGX hGY E.underlying.presentation B
          hFlat E.linearization.hTriple) ∧
      ∃ j : (dmStackDerivedPullback cover hZ hP).obj (DerivedCategory.Q.obj N.R) ≅
          (dmStackDerivedPullback p hX hP).obj E.E,
        Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism cover hZ hP)
          (inducedEtaleRingedToposMorphism p hX hP) N.R
          E.underlying.resolution j ∧
        DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX
          E.linearization.hTriple j E.sourceDescent ∧
        N.w ≫ Zcot =
          j.hom ≫ (dmStackDerivedPullback p hX hP).map E.underlying.morphism ≫ Xcot ∧
        J N.R j := by
  intro Zcot Xcot iZ iX B hcot
  let w := (j.hom ≫ (dmStackDerivedPullback p hX hP).map E.underlying.morphism ≫ Xcot) ≫ inv Zcot
  let N : AbsoluteMixedStageModel f hZ hB cover := ⟨hP, A, R, lo, hi, neg, zero, w⟩
  refine ⟨N, iZ, iX, B, hcot, j, hj, hm, ?_, terms⟩
  change w ≫ Zcot = j.hom ≫ (dmStackDerivedPullback p hX hP).map E.underlying.morphism ≫ Xcot
  unfold w
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms
