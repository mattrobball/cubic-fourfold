module

public import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent
import all HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.groupSchemeActionTriple_isDeligneMumford
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.good_pair_cech_action_transition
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

/-- The mixed obstruction descent criterion evaluated on the actual good-pair torsors is the labelled marking and cotangent comparison equality on every stage. -/
theorem truncatedMixedObstructionDescent_iff {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} {r₁ r₀ : ℕ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hTriple := groupSchemeActionTriple_isDeligneMumford T M hX
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (C₀ : RelativeDmCotangentPresentation M.toBase)
      {K : DerivedCategory (DifferentialStackModules M.X)}
      (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C₀.cotangentObject hX hS))
      (desc : EquivariantActionGroupoidDescent S T.X hX act K hGX
        (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _)),
      ∀ A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀,
      IsTruncatedMixedObstructionDescent X act C₀ φ desc A ↔
      ∀ a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension,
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
    let f := (A.diagram.stage a).left
    ∃ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (hP : IsDeligneMumford P.X)
      (O : DmTorsorActionOverlap cover p act)
      (C : RelativeDmCotangentPresentation u),
      IsTwoCartesian cover p (a.toQuotient q).left (stackActionQuotientAtlasMap T X.stack X.action).left ∧
      IsTwoCartesian p u M.toBase t ∧
      O.transition = (a.cechActionTransition q M p e).val ∧
      let Zcot := (RelativeDmCotangentDescent hZ hP (A.stageBase a).1 hU f u cover b cell
        (A.stage a).presentation C).val
      let Xcot := (RelativeDmCotangentDescent hX hP hS hU M.toBase u p t e C₀ C).val
      IsIso Zcot ∧ IsIso Xcot ∧
      ∃ j : (dmStackDerivedPullback cover hZ hP).obj (DerivedCategory.Q.obj (A.stage a).resolution) ≅
          (dmStackDerivedPullback p hX hP).obj K,
        DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX
          hTriple j desc ∧
        let trunc := (DerivedCategory.TStructure.t (C := DifferentialStackModules P.X)).truncGE (-1)
        (dmStackDerivedPullback cover hZ hP).map (A.stage a).morphism ≫ Zcot ≫
            (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
          j.hom ≫ dmTruncatedPullback p hX hP φ ≫ trunc.map Xcot := by
  intro S T M base hX hS hGX hTriple q D act C₀ K φ desc A
  rfl

end HodgeAtoms
