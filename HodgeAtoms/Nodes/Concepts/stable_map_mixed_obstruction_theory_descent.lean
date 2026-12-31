module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import Mathlib.CategoryTheory.Monoidal.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Specialize the general mixed-stage obstruction-theory descent to the genus-zero
stable-map stack with postcomposition restricted along a homomorphism `ρ : T' ⟶ T`
from a coordinate split torus (in particular any isogeny or the identity). -/
@[blueprint "stable_map_mixed_obstruction_theory_descent"]
theorem stableMapMixedObstructionTheoryDescent
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (r : ℕ) (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let hT' : IsSplitTorusOver T' := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let M := X.toStackOver
    let act : DmStackGroupAction (G := T'.X) M.X M.toBase :=
      (torusStableMapPostcompositionAction Y T' hT' n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T' X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ (actS : DmStackGroupAction (G := T'.X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T'.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T'.X.hom))
      (r₁ r₀ : ℕ), E.underlying.HasRanks r₁ r₀ →
      let v := (r₀ : ℤ) - r₁
      ∀ i : ℤ, ∃ (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons i) 0 r₁ r₀)
        (H : EdidinGrahamVirtualConeHypotheses A),
        IsAbsoluteMixedObstructionDescent X E A ∧
        (∀ a c : EdidinGrahamStablePair (K := ℂ) r i X.toStackOver.chowDimension,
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
  intro S T' hT' X M act base hS hGX hGS q D actS hactS m E r₁ r₀ hRanks
  have hrealizes : DmActionRealizesCoherentAction (X := X.stack) act X.action :=
    stableMapDmActionRealizesCoherentAction Y T hT r ρ n β
  clear_value act
  exact absoluteMixedObstructionTheoryDescent X act hrealizes actS hactS m E r₁ r₀ hRanks

end HodgeAtoms
