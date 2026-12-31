module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso
public import HodgeAtoms.Nodes.Concepts.relative_pot_terms_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import Mathlib.Analysis.InnerProductSpace.Adjoint

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.stages
import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_flat

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Descend the linearized resolution and arrow to the induced diagram of
mixed spaces, retaining cochain identifications on both projection squares. -/
theorem absoluteMixedPresentedDescent {k : Type} [Field k] {r : ℕ}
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
      ∀ i : ℤ, ∃ A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons i) 0 r₁ r₀,
        A.diagram = D.inducedDiagram i X.toStackOver.chowDimension ∧
        IsAbsoluteMixedObstructionDescent X E A ∧
        (∀ a c : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension,
          Sheaf.IsPresentedCochainPullbackIso
            (inducedEtaleRingedToposMorphism (a.commonFst c q).left
              ((X.comparisons i).mixedDM a).1 ((X.comparisons i).comparisonDM a c).1)
            (A.stage a).resolution (A.common a c).resolution (A.fstPullback a c).comparison ∧
          Sheaf.IsPresentedCochainPullbackIso
            (inducedEtaleRingedToposMorphism (a.commonSnd c q).left
              ((X.comparisons i).mixedDM c).1 ((X.comparisons i).comparisonDM a c).1)
            (A.stage c).resolution (A.common a c).resolution (A.sndPullback a c).comparison) := by
  intro S T M base hS hGX hGS q D act hact actS hactS m E r₁ r₀ hr i
  let δ := D.inducedDiagram i X.toStackOver.chowDimension
  let I := EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension
  obtain ⟨R, hR, hmark, hcomp⟩ :=
    absoluteMixedMarkedStages X act hact actS hactS m E r₁ r₀ hr i
  have common := fun a c : I =>
    RelativePerfectObstructionTheory.exists_commonPresentedPullback
      (p := δ.stage a) (q := δ.stage c) (t := δ.common a c)
      (R a) (R c) ((X.comparisons i).comparisonDM a c).1
      (absoluteMixedCommonBase_smoothAlgebraicStack q a c).1
      (a.commonFst c q) (a.commonFst c D.baseAction)
      (a.commonSnd c q) (a.commonSnd c D.baseAction) (δ.fstCell a c) (δ.sndCell a c)
      (inducedDiagram_cartesian D a c).1 (inducedDiagram_cartesian D a c).2
      (isRepresentableWith_flat_of_smooth (absoluteMixedCommonFst_isRepresentableWith_smooth q a c))
      (isRepresentableWith_flat_of_smooth (absoluteMixedCommonSnd_isRepresentableWith_smooth q a c))
      (hcomp a c)
  choose G b d hg using common
  let A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons i) 0 r₁ r₀ :=
    { diagram := δ
      stageBase := fun a => absoluteMixedStageBase_smoothAlgebraicStack (q := q) a
      commonBase := absoluteMixedCommonBase_smoothAlgebraicStack q
      stage := R
      common := G
      stageRanks := hR
      commonRanks := fun a c => (hg a c).1 _ _ (hR a)
      fstPullback := b
      sndPullback := d }
  exact ⟨A, rfl, isAbsoluteMixedObstructionDescent_of_markedStages X E A hact hmark,
    fun a c => (hg a c).2⟩

end HodgeAtoms
