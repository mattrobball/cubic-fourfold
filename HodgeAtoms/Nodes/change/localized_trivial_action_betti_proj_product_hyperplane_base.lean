module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- The base scheme as a stack over itself. -/
noncomputable abbrev baseStackL (S : Scheme.{u}) : StackOver S :=
  ⟨schemeStack S, schemeStackMap (𝟙 S)⟩

/-- The structure morphism of a stack over a scheme to the base stack. -/
noncomputable def toBaseHomL {S : Scheme.{u}} (X : StackOver S) :
    StackOver.Hom X (baseStackL S) :=
  StackOver.Hom.mk' X.toBase (fun _ _ => rfl)

/-- The underlying strong transformation of `toBaseHomL` is the structure map. -/
theorem toBaseHomL_left {S : Scheme.{u}} (X : StackOver S) :
    (toBaseHomL X).left = X.toBase := by
  dsimp only [toBaseHomL, StackOver.Hom.mk', StackOver.toOver, baseStackL]
  rfl

/-- The base stack is the base scheme over itself, separated of finite type. -/
theorem baseStackL_dm (K : Type u) [Field K] :
    IsSeparatedDMFiniteType (baseStackL (Spec (CommRingCat.of K))) := by
  have hProper : IsProper (𝟙 (Spec (CommRingCat.of K))) := inferInstance
  letI : IsSeparated (Over.mk (𝟙 (Spec (CommRingCat.of K)))).hom :=
    hProper.toIsSeparated
  letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (CommRingCat.of K)))).hom :=
    hProper.toLocallyOfFiniteType
  letI : QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of K)))).hom := by
    show QuasiCompact (𝟙 (Spec (CommRingCat.of K)))
    rw [AlgebraicGeometry.quasiCompact_iff_compactSpace]
    infer_instance
  exact schemeStackOver_dm_ft (Over.mk (𝟙 (Spec (CommRingCat.of K))))

/-- The structure map of a stack over a field to the base stack is flat. -/
theorem dmStack_toSpec_flatL {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X) :
    IsFlatMorphismDMStacks (toBaseHomL Y).left := by
  rw [toBaseHomL_left]
  exact dmStack_toSpec_flat Y hY

/-- The structure map of an integral closed substack over a field, viewed through `toBaseHomL`,
has pure relative dimension its dimension. -/
theorem dmStack_whole_toBaseHomL_isPureRelativeDimension {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (I : IntegralSubstack.IntegralClosedSubstack Y) (d : ℕ)
    (hd : I.dimension = (d : WithBot ℕ∞)) :
    IsPureRelativeDimensionDMStacks
      (Over.Hom.left (toBaseHomL (I.W.toStackOver Y))) d := by
  rw [toBaseHomL_left]
  exact dmStack_toSpec_isPureRelativeDimension K Y I d hd

/-- The second projection of the product `P^n × Y` is flat of pure relative dimension `n`. -/
theorem projProductPr_flat_pureL (K : Type u) [Field K] (n : ℕ)
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y) :
    IsFlatMorphismDMStacks
        (StackOver.twoFibreProductSnd (toBaseHomL (projStack K n))
          (toBaseHomL Y)).left ∧
      IsPureRelativeDimensionDMStacks
        (StackOver.twoFibreProductSnd (toBaseHomL (projStack K n))
          (toBaseHomL Y)).left n := by
  let sq := stackTwoFibreProductCartesianSquare (projStack K n).toBase Y.toBase
  have hf : IsFlatMorphismDMStacks (projStack K n).toBase :=
    dmStack_toSpec_flat (projStack K n) (projStack_dm K n).1
  have hp : IsPureRelativeDimensionDMStacks (projStack K n).toBase n :=
    projStack_toBase_pure K n
  have hleft : (StackOver.twoFibreProductSnd (toBaseHomL (projStack K n))
      (toBaseHomL Y)).left = sq.snd := by
    dsimp only [toBaseHomL, baseStackL, stackTwoFibreProductCartesianSquare,
      StackOver.twoFibreProductSnd]
    rfl
  rw [hleft]
  exact twoCartesianSquare_snd_flat_pure sq hf hp

end HodgeAtoms.Stack
