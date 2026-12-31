module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso
public import HodgeAtoms.Nodes.Concepts.relative_pot_terms_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import Mathlib.Analysis.InnerProductSpace.Adjoint

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marking.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.common
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_common_base_smooth

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false


/-- A candidate stage resolution and the desired obstruction arrow upstairs.
The arrow on the stage itself is not part of this datum. -/
structure AbsoluteMixedStageModel
    {Z W P : StackInGroupoids.{0}} (f : StackInGroupoids.Hom Z W)
    (hZ : IsDeligneMumford Z) (hW : IsAlgebraicStack W)
    (cover : StackInGroupoids.Hom P Z) where
  hP : IsDeligneMumford P
  A : RelativeDmCotangentPresentation f
  R : CochainComplex (DifferentialStackModules Z) ℤ
  lo : R.IsStrictlyGE (-1)
  hi : R.IsStrictlyLE 0
  neg : SheafOfModules.isFiniteLocallyFree
    (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X (-1))
  zero : SheafOfModules.isFiniteLocallyFree
    (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X 0)
  w : (dmStackDerivedPullback cover hZ hP).obj (DerivedCategory.Q.obj R) ⟶
    (dmStackDerivedPullback cover hZ hP).obj (A.cotangentObject hZ hW)

/-- The theory has the specified terms and cotangent presentation, and
pulling back its arrow gives exactly the specified arrow upstairs. -/
def AbsoluteMixedStageModel.realizes
    {Z W P : StackInGroupoids.{0}} {f : StackInGroupoids.Hom Z W}
    {hZ : IsDeligneMumford Z} {hW : IsAlgebraicStack W}
    {cover : StackInGroupoids.Hom P Z}
    (N : AbsoluteMixedStageModel f hZ hW cover)
    (T : RelativePerfectObstructionTheory f hZ hW) : Prop :=
  ∃ (ψ : DerivedCategory.Q.obj N.R ⟶ N.A.cotangentObject hZ hW)
    (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map ψ))
    (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map ψ)),
    (dmStackDerivedPullback cover hZ N.hP).map ψ = N.w ∧
    T = ⟨N.A, N.R, N.lo, N.hi, N.neg, N.zero, ψ, h₀, h₁⟩

/-- The marked source and cotangent comparisons of a candidate resolution
on a principal cover, together with the prescribed term ranks. -/
def IsAbsoluteMixedStageModel {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} (r₁ r₀ : ℕ) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ {act : DmStackGroupAction (G := T.X) M.X M.toBase}
      {actS : DmStackGroupAction (G := T.X) base.X base.toBase}
      {m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS},
      EquivariantPerfectObstructionTheory (X := M) (Y := base) m hX hS hGX hGS (inferInstance : Flat T.X.hom) →
      ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
        (f : StackInGroupoids.Hom (a.mixed q).X (a.mixed D.baseAction).X)
        (hB : IsAlgebraicStack (a.mixed D.baseAction).X),
        AbsoluteMixedStageModel f ((X.comparisons v).mixedDM a).1 hB (a.principalProjection q).left → Prop := by
  intro S T M base hX hS hGX hGS q D act actS m E a f hB N
  exact
    let Z := a.mixed q
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let hZ := ((X.comparisons v).mixedDM a).1
    let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
    let hP := N.hP
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Z.X).inv).obj (N.R.X (-1))) r₁ ∧
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Z.X).inv).obj (N.R.X 0)) r₀ ∧
    ∃ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left))
      (afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).vcomp p)
        ((a.cechActionTransition q M p e).val.vcomp act.smul))
      (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left))
      (C : RelativeDmCotangentPresentation u),
      IsTwoCartesianWithCell (a.toQuotient q).left
          (stackActionQuotientAtlasMap T X.stack X.action).left cover p sqAtlas ∧
      IsTwoCartesianWithCell M.toBase t p u e ∧
      a.atlasRouteEquality X act p e sqAtlas afterAction actAtlasCell ∧
      HasLabelledAtlasCell X act actAtlasCell a p e sqAtlas ∧
      let O := a.markedActionOverlap q M act p e afterAction
      let Zcot := (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell
        N.A C).val
      let Xcot := (RelativeDmCotangentDescent hX hP hS hU M.toBase u p t e E.underlying.presentation C).val
      ∃ (iZ : IsIso Zcot) (iX : IsIso Xcot) (B : RelativeDmCotangentPresentation m.onProduct),
      DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX E.linearization.hTriple
        (@asIso _ _ _ _ Zcot iZ ≪≫ (@asIso _ _ _ _ Xcot iX).symm)
        (dmCotangentActionDescent m hX hS hGX hGS E.underlying.presentation B
          (inferInstance : Flat T.X.hom) E.linearization.hTriple) ∧
      ∃ j : (dmStackDerivedPullback cover hZ hP).obj (DerivedCategory.Q.obj N.R) ≅
          (dmStackDerivedPullback p hX hP).obj E.E,
        Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism cover hZ hP)
          (inducedEtaleRingedToposMorphism p hX hP) N.R
          E.underlying.resolution j ∧
        DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX
          E.linearization.hTriple j E.sourceDescent ∧
        N.w ≫ Zcot =
          j.hom ≫ (dmStackDerivedPullback p hX hP).map E.underlying.morphism ≫ Xcot

end HodgeAtoms
