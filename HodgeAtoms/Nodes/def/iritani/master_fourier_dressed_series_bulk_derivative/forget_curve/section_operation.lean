module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.pullback_tensor_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_twist
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_eval_divisor

import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.chart_section_twist
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_normalization_evaluation
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  structureSheafCommRing rationalSectionRepresentative.pullback

/-- Twisting the pullback by the Cartier line of a section adds the section pushforward. -/
theorem mixedForgetSectionOperation
    {K : Type} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y) (hq : IsFlatMorphismDMStacks q.left)
    (hpure : IsPureRelativeDimensionDMStacks q.left 1)
    (s : StackOver.Hom Y X)
    (Gamma : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (s.left.vcomp q.left) (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor))
    (hs : IsStackRegularClosedImmersionOfCodimension 1 s.left)
    (D : StackEffectiveCartierDivisor X.X hX.1)
    (hD : ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      letI := StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D
      (locallyFreeSectionZeroSubstack hX.1
          (StackEffectiveCartierDivisor.lineBundle hX.1 D)
          ⟨inferInstance, inferInstance⟩
          (StackEffectiveCartierDivisor.canonicalSection hX.1 D)).objects.prop ⟨op T⟩ x ↔
        ∃ y : (StackOver.toOver Y).left.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((s.left.app ⟨op T⟩).toFunctor.obj y ≅ x))
    (hproper : IsProperMorphismDMStacks hY hX s)
    (L : SheafOfModules.{1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (M : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) M]
    (e : let toComm := SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).hom
         let fromComm := SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv
         let P := rationalSectionPullbackTarget q.left hX.1 hY.1 L
         let N := fromComm.obj (StackEffectiveCartierDivisor.lineBundle hX.1 D)
         M ≅ fromComm.obj (TauCeti.SheafOfModules.tensorProduct
           (structureSheafCommRing X.X.toSchPseudofunctor) (toComm.obj P) (toComm.obj N)))
    (j : ℤ) (t : rationalChowGroup Y.X (j - 1)) :
    let Q := fun k : ℤ => (rationalChowReindex (X := X.X)
      (show k - 1 + ((1 : ℕ) : ℤ) = k by omega)).comp
        (rationalChowFlatPullback hX hY q hq 1 hpure (k - 1))
    firstChernChowOperation X hX M j (Q j t) =
      Q (j - 1) (firstChernChowOperation Y hY L (j - 1) t) +
      chowProperPushforward K (j - 1) hY hX s hproper t := by
  have h := firstChern_section_twist_of_chart_evaluation hX hY q hq hpure s Gamma hs D hD
    (@section_case_normalization_evaluation K _ X hX
      (StackEffectiveCartierDivisor.lineBundle hX.1 D)
      (StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D)
      (StackEffectiveCartierDivisor.canonicalSection hX.1 D)) hproper L M e (j - 1) t
  dsimp only [LinearMap.comp_apply]
  rw [firstChernChowOperation_reindex X hX M _ (by omega), rationalChowReindex_apply,
    rationalChowReindex_apply]
  exact h

end HodgeAtoms.Stack
