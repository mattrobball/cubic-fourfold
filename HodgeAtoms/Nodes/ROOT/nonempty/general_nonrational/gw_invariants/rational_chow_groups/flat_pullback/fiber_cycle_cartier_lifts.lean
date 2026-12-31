module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_snd_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_cartier_lifts_source_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_cartier_lifts_proper

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step 1 of `flat_pullback_normalized_divisor_fiber_cycle_cartier`: the proper lifts
`h_Z : source(N_Z) → X'` into the 2-fibre product exist and are compatible over `X`
with the normalization maps. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle_cartier_lifts"]
theorem flat_pullback_normalized_divisor_fiber_cycle_cartier_lifts
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) :
    let C := {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z}
    letI : Finite C := inverse_image_components_finite hX hY f hf W
    letI : Fintype C := Fintype.ofFinite C
    let IW := {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    ∀ (N : ∀ Z : C, normalizationDatum X Z.1)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
      (φ : ∀ Z : C, substackFunctionField Y W →+* substackFunctionField X Z.1)
      (hPull : ∀ Z : C,
        ∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ (φ Z))
      (hQ : IsDeligneMumford
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f))
      (hf' : IsFlatMorphismDMStacks
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          f).left)
      (hn' : IsPureRelativeDimensionDMStacks
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          f).left n),
      ∃ (hZ : ∀ Z : C, StackOver.Hom (N Z).source
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f))
        (hhZ : ∀ Z : C, IsProperMorphismDMStacks
          ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
            (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z)),
        ∀ Z : C, Nonempty
          (((show (N Z).source.X.toSchPseudofunctor ⟶
              (StackOver.twoFibreProduct
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f).X.toSchPseudofunctor from (hZ Z).left) ≫
            (show (StackOver.twoFibreProduct
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f).left)) ≅
            (((show (N Z).source.X.toSchPseudofunctor ⟶
                (Z.1.W.toStackOver X).X.toSchPseudofunctor from ((N Z).nu).left) ≫
              (show (Z.1.W.toStackOver X).X.toSchPseudofunctor ⟶
                X.X.toSchPseudofunctor from (ClosedSubstack.inclusionOver X Z.1.W).left)) ≫
              (𝟙 X.X.toSchPseudofunctor))) := by
  classical
  intro C IW N hd φ hPull hQ hf' hn'
  let inclW : StackOver.Hom (W.W.toStackOver Y) Y := ClosedSubstack.inclusionOver Y W.W
  let p : StackOver.Hom ν.source Y :=
    (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ inclW)
  have hp : IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩
      hY p :=
    dmStackProperComposition _ _ _ ν.nu inclW
      (normalization_morphism_proper Y W ν) (closed_inclusion_proper Y W)
  have hsnd : IsProperMorphismDMStacks hQ hX (StackOver.twoFibreProductSnd p f) :=
    twoFibreProductSnd_isProper_of_isTwoCartesian hY hX
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ f p hQ hp
  have key : ∀ Z : C, ∃ (fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y)),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
        ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left)) ∧
      SubstackFunctionFieldPullback Y X W Z.1 fZ (φ Z) ∧
      ∃ a : StackOver.Hom (N Z).source ν.source,
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (a.left.vcomp (ν.nu.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left))
          ((N Z).nu.left.vcomp
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left))) :=
    fun Z => flat_pullback_normalized_divisor_fiber_cycle_cartier_lifts_source_lift
      K hX hY f hf n hn k hk W hW ν N hd φ hPull Z
  choose fZ hmod hpull a hacomp using key
  let b : ∀ Z : C, StackOver.Hom (N Z).source X :=
    fun Z => (show (N Z).source.toOver ⟶ X.toOver from
      (N Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
  have hθ : ∀ Z : C, @Iso ((N Z).source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (N Z).source.X.toSchPseudofunctor)
        (G := Y.X.toSchPseudofunctor))
      ((a Z).left.vcomp p.left)
      (((b Z).left).vcomp f.left) := by
    intro Z
    have isoOfMod : ∀ {F : SchPseudofunctor.{u}} {η θ : F ⟶ Y.X.toSchPseudofunctor},
        Pseudofunctor.StrongTrans.Modification η θ →
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory η θ) := by
      intro F η θ Γ
      have hG : ∀ a, IsGroupoid ((Y.X.toSchPseudofunctor).obj a) :=
        fun a => inferInstance
      have := hG
      let Γ' : η ⟶ θ := ⟨Γ⟩
      exact ⟨asIso Γ'⟩
    let e1 := Classical.choice (hacomp Z)
    let e2m := Classical.choice (hmod Z)
    let m2 : Pseudofunctor.StrongTrans.Modification
        ((N Z).nu.left.vcomp ((fZ Z).left.vcomp
          (ClosedSubstack.inclusionOver Y W.W).left))
        ((N Z).nu.left.vcomp
          ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left)) :=
      (Pseudofunctor.StrongTrans.whiskerLeft (N Z).nu.left
        (Pseudofunctor.StrongTrans.Hom.of e2m)).as
    let m : Pseudofunctor.StrongTrans.Modification
        ((a Z).left.vcomp p.left) ((b Z).left.vcomp f.left) :=
      e1.hom.as.vcomp (m2.vcomp
        (Pseudofunctor.StrongTrans.associator (N Z).nu.left
          (ClosedSubstack.inclusionOver X Z.1.W).left f.left).symm.hom.as)
    exact Classical.choice (isoOfMod m)
  let L : ∀ Z : C, StackOver.Hom (N Z).source (StackOver.twoFibreProduct p f) :=
    fun Z => (StackOver.twoFibreProductLiftWithCells p f (a Z) (b Z) (hθ Z)).1
  refine ⟨L, ?_, ?_⟩
  · intro Z
    exact flat_pullback_normalized_divisor_fiber_cycle_cartier_lifts_proper
      ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
        (N Z).sourceWhole.isFiniteType⟩
      hX p f hQ (L Z) (b Z)
      (normalization_pushforward_proper X Z.1 (N Z)) hsnd
      ⟨(StackOver.twoFibreProductLiftWithCells p f (a Z) (b Z) (hθ Z)).2.2⟩
  · intro Z
    exact ⟨(StackOver.twoFibreProductLiftWithCells p f (a Z) (b Z) (hθ Z)).2.2 ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor ((b Z).left)).symm⟩

end HodgeAtoms.Stack

