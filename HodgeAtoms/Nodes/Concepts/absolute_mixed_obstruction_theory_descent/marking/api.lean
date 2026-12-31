module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
import all HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.good_pair_cech_action_transition
public import HodgeAtoms.Nodes.Concepts.good_pair_marked_action_overlap
public import HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.def.stack_layer.edidin_graham_descended_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Topology.Category.TopCat.Monoidal

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A single stage together with the two Cartesian markings and the
equivariant chain identification on its principal cover. -/
def IsAbsoluteMixedMarkedStage {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} :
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
        RelativePerfectObstructionTheory f ((X.comparisons v).mixedDM a).1 hB → Prop := by
  intro S T M base hX hS hGX hGS q D act actS m E a f hB R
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
    ∃ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (hP : IsDeligneMumford P.X)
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
        R.presentation C).val
      let Xcot := (RelativeDmCotangentDescent hX hP hS hU M.toBase u p t e E.underlying.presentation C).val
      IsIso Zcot ∧ IsIso Xcot ∧
      ∃ j : (dmStackDerivedPullback cover hZ hP).obj (DerivedCategory.Q.obj R.resolution) ≅
          (dmStackDerivedPullback p hX hP).obj E.E,
        Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism cover hZ hP)
          (inducedEtaleRingedToposMorphism p hX hP) R.resolution
          E.underlying.resolution j ∧
        DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX
          E.linearization.hTriple j E.sourceDescent ∧
        (dmStackDerivedPullback cover hZ hP).map R.morphism ≫ Zcot =
          j.hom ≫ (dmStackDerivedPullback p hX hP).map E.underlying.morphism ≫ Xcot

/-- The marked stage conditions assemble independently of all common spaces. -/
theorem isAbsoluteMixedObstructionDescent_of_markedStages {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} {r₁ r₀ : ℕ} :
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
      ∀ (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hX hS hGX hGS (inferInstance : Flat T.X.hom))
        (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀),
        DmActionRealizesCoherentAction (X := X.stack) act X.action →
        (∀ a, IsAbsoluteMixedMarkedStage (v := v) X E a (A.diagram.stage a).left
          (A.stageBase a).1 (A.stage a)) → IsAbsoluteMixedObstructionDescent X E A := by
  intro S T M base hX hS hGX hGS q D act actS m E A h hstage
  exact ⟨h, hstage⟩

end HodgeAtoms
