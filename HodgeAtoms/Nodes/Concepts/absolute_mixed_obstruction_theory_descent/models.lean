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

import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.upstairs
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover_models.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.common_injective

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Descend the marked resolutions, with compatible arrows on the
comparison spaces whenever the prescribed arrows are realized. -/
theorem absoluteMixedStageModels {k : Type} [Field k] {r : ℕ}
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
          ∀ (a c : I)
            (R : RelativePerfectObstructionTheory (δ.stage a).left ((X.comparisons i).mixedDM a).1 (B a))
            (F : RelativePerfectObstructionTheory (δ.stage c).left ((X.comparisons i).mixedDM c).1 (B c)),
            (N a).realizes R → (N c).realizes F →
            RelativePerfectObstructionTheory.HasPresentedCommonComparison
            (p := δ.stage a) (q := δ.stage c) (t := δ.common a c)
            R F ((X.comparisons i).comparisonDM a c).1
            (absoluteMixedCommonBase_smoothAlgebraicStack q a c).1
            (a.commonFst c q) (a.commonFst c D.baseAction)
            (a.commonSnd c q) (a.commonSnd c D.baseAction) (δ.fstCell a c) (δ.sndCell a c) := by
  intro S T M base hS hGX hGS q D act ha actS hs m E r₁ r₀ hr i δ I B
  obtain ⟨N, hN, h⟩ := absoluteMixedCoverModels X act ha actS hs m E r₁ r₀ hr i
  refine ⟨N, hN, ?_⟩
  intro a c R F hR hF
  obtain ⟨hW, inj⟩ := goodPairCommonCotangentInjective a c q
    ((X.comparisons i).comparisonDM a c).1 ((X.comparisons i).mixedDM a).1 (N a).hP
  exact hasPresentedCommonComparison_of_cover (p := δ.stage a) (q := δ.stage c)
    (t := δ.common a c) (N a) (N c) ((X.comparisons i).comparisonDM a c).1
    (absoluteMixedCommonBase_smoothAlgebraicStack q a c).1
    (a.commonFst c q) (a.commonFst c D.baseAction)
    (a.commonSnd c q) (a.commonSnd c D.baseAction) (δ.fstCell a c) (δ.sndCell a c)
    (StackOver.twoFibreProductFst (a.commonFst c q) (a.principalProjection q)).left hW
    (h a c hW) (fun P A => inj (absoluteMixedCommonBase_smoothAlgebraicStack q a c).1 P A)
    R F hR hF

end HodgeAtoms
