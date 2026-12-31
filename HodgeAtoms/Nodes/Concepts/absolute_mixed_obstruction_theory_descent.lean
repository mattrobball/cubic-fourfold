module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso
public import HodgeAtoms.Nodes.Concepts.relative_pot_terms_cartesian
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass
import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass.api
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.presented
import HodgeAtoms.Nodes.Concepts.absolute_mixed_cone_hypotheses

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Descend a globally presented equivariant absolute perfect obstruction theory of constant
term ranks on a separated finite-type Deligne–Mumford stack over a field with a coordinate
split-torus slice action to the Edidin–Graham mixed stages and common comparison spaces,
including cochain-level comparisons of the presenting resolutions on common spaces. -/
@[blueprint "absolute_mixed_obstruction_theory_descent"]
theorem absoluteMixedObstructionTheoryDescent {k : Type} [Field k] {r : ℕ}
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
      let v := (r₀ : ℤ) - r₁
      ∀ i : ℤ, ∃ (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons i) 0 r₁ r₀)
        (H : EdidinGrahamVirtualConeHypotheses A),
        IsAbsoluteMixedObstructionDescent X E A ∧
        (∀ a c : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension,
          Sheaf.IsPresentedCochainPullbackIso
            (inducedEtaleRingedToposMorphism (a.commonFst c q).left
              ((X.comparisons i).mixedDM a).1 ((X.comparisons i).comparisonDM a c).1)
            (A.stage a).resolution (A.common a c).resolution (A.fstPullback a c).comparison ∧
          Sheaf.IsPresentedCochainPullbackIso
            (inducedEtaleRingedToposMorphism (a.commonSnd c q).left
              ((X.comparisons i).mixedDM c).1 ((X.comparisons i).comparisonDM a c).1)
            (A.stage c).resolution (A.common a c).resolution (A.sndPullback a c).comparison) ∧
        (∀ hv : i = v,
          ∀ a, (tequivariantVirtualFundamentalClass (show i = 0 + (r₀ : ℤ) - r₁ by omega) A H).val a =
            rationalChowReindex (X := (a.mixed q).X) (by omega)
              (behrendFantechiVirtualClass ((X.comparisons i).mixedDM a) (A.stageBase a)
                (A.diagram.stage a) (A.stage a) (H.stage a))) := by
  intro S T M base hS hGX hGS q D act hrealizes actS hactS m E r₁ r₀ hRanks v i
  obtain ⟨A, hA, hd, hc⟩ := absoluteMixedPresentedDescent X act hrealizes actS hactS m E r₁ r₀ hRanks i
  obtain ⟨H⟩ := absoluteMixedConeHypotheses A hA
  refine ⟨A, H, hd, hc, ?_⟩
  intro hv a
  have hv' : i = 0 + (r₀ : ℤ) - r₁ := by omega
  exact tequivariantVirtualFundamentalClass_val hv' A H a

end HodgeAtoms
