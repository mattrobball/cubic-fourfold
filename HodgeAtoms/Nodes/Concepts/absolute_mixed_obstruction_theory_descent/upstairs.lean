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

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.model

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover_models

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.api
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Construct the marked resolutions and compare their prescribed arrows
on the principal cover of each common space. -/
theorem absoluteMixedCoverModels {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action)
      (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T.X.hom))
      (r₁ r₀ : ℕ), E.underlying.HasRanks r₁ r₀ →
      ∀ i : ℤ,
        let δ := D.inducedDiagram i X.toStackOver.chowDimension
        let I := EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension
        let B := fun a : I => (absoluteMixedStageBase_smoothAlgebraicStack (q := q) a).1
        ∃ N : ∀ a : I, AbsoluteMixedStageModel (δ.stage a).left
            ((X.comparisons i).mixedDM a).1 (B a) (a.principalProjection q).left,
          (∀ a, IsAbsoluteMixedStageModel (v := i) X r₁ r₀ E a (δ.stage a).left (B a) (N a)) ∧
          ∀ (a c : I) (hW : IsDeligneMumford
            (StackOver.twoFibreProduct (a.commonFst c q) (a.principalProjection q)).X),
            AbsoluteMixedStageModel.onCommonCover
            (p := δ.stage a) (q := δ.stage c) (t := δ.common a c)
            (N a) (N c) ((X.comparisons i).comparisonDM a c).1
            (absoluteMixedCommonBase_smoothAlgebraicStack q a c).1
            (a.commonFst c q) (a.commonFst c D.baseAction)
            (a.commonSnd c q) (a.commonSnd c D.baseAction) (δ.fstCell a c) (δ.sndCell a c)
            (StackOver.twoFibreProductFst (a.commonFst c q) (a.principalProjection q)).left hW := by
  intro S T M base hS hGX hGS q D act ha actS hb m E r₁ r₀ hr i δ I B
  obtain ⟨cell, hmul, n, neutralCell, hn, stages⟩ := absoluteMixedTermStages X act ha actS hb m E i
  choose N hN using stages
  refine ⟨N, ?_, ?_⟩
  · intro a
    exact isAbsoluteMixedStageModel_of_termwise (v := i) X r₁ r₀ cell n neutralCell E hr a
      (δ.stage a).left (B a) (N a) (hN a)
  · intro a c hW
    exact absoluteMixedTermCommon X act ha actS hb m E i cell hmul n neutralCell hn a c (N a) (N c)
      (hN a) (hN c) hW

end HodgeAtoms
