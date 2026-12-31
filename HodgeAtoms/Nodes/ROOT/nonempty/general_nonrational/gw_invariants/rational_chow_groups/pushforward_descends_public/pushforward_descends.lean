module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u




/-- Proper cycle pushforward preserves rational equivalence. The induced quotient map
commutes with `chowProperPushforward` through `rationalChowQuotientComparison`, which uses
the principal-cycle comparison on the full normalization fibre. The two induced maps
have the quotient class formula and preserve identities and composition. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends"]
theorem pushforward_descends (K : Type u) [Field K] (k : ℤ) :
    let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X
    let R {X : StackOver B} (hX : Good X) := rationalEquivalenceSubspace K X hX k
    let comparison {X : StackOver B} (hX : Good X) :=
      (rationalChowQuotientComparison X hX k).exists.choose
    let classOf {X : StackOver B} (hX : Good X) :=
      (comparison hX).toLinearMap.comp (R hX).mkQ
    ∃ hdesc : ∀ {X Y : StackOver B} (hX : Good X) (hY : Good Y)
        (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p),
        Submodule.map (cyclePushforward hX hY p hp k) (R hX) ≤ R hY,
      let quotientPush {X Y : StackOver B} (hX : Good X) (hY : Good Y)
          (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) :=
        (R hX).mapQ (R hY) (cyclePushforward hX hY p hp k)
          (Submodule.map_le_iff_le_comap.mp (hdesc hX hY p hp))
      (∀ {X Y : StackOver B} (hX : Good X) (hY : Good Y)
          (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p),
          (chowProperPushforward K k hX hY p hp).comp (comparison hX).toLinearMap =
            (comparison hY).toLinearMap.comp (quotientPush hX hY p hp) ∧
          ∀ α, quotientPush hX hY p hp ((R hX).mkQ α) =
            (R hY).mkQ (cyclePushforward hX hY p hp k α) ∧
            chowProperPushforward K k hX hY p hp (classOf hX α) =
              classOf hY (cyclePushforward hX hY p hp k α)) ∧
      (∀ {X : StackOver B} (hX : Good X),
          ∃ hid : IsProperMorphismDMStacks hX hX (𝟙 (StackOver.toOver X)),
            quotientPush hX hX (𝟙 (StackOver.toOver X)) hid = LinearMap.id ∧
            chowProperPushforward K k hX hX (𝟙 (StackOver.toOver X)) hid = LinearMap.id) ∧
      (∀ {X Y Z : StackOver B} (hX : Good X) (hY : Good Y) (hZ : Good Z)
          (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z)
          (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q),
          ∃ hpq : IsProperMorphismDMStacks hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q),
            quotientPush hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q) hpq =
              (quotientPush hY hZ q hq).comp (quotientPush hX hY p hp) ∧
            chowProperPushforward K k hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q) hpq =
              (chowProperPushforward K k hY hZ q hq).comp
                (chowProperPushforward K k hX hY p hp)) := by
  intro B Good R comparison classOf
  have hdesc : ∀ {X Y : StackOver B} (hX : Good X) (hY : Good Y)
      (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p),
      Submodule.map (cyclePushforward hX hY p hp k) (R hX) ≤ R hY :=
    fun hX hY p hp => cyclePushforward_preservesRationalEquivalence K k hX hY p hp
  refine ⟨hdesc, ?_, ?_, ?_⟩
  · intro X Y hX hY p hp
    let pQuot := (R hX).mapQ (R hY) (cyclePushforward hX hY p hp k)
      (Submodule.map_le_iff_le_comap.mp (hdesc hX hY p hp))
    have htransport :
        (chowProperPushforward K k hX hY p hp).comp (comparison hX).toLinearMap =
          (comparison hY).toLinearMap.comp pQuot := by
      apply (R hX).quot_hom_ext
      intro α
      simp [comparison, pQuot, chowProperPushforward, LinearMap.comp_apply]
    refine ⟨htransport, fun α => ⟨rfl, ?_⟩⟩
    exact LinearMap.congr_fun htransport ((R hX).mkQ α)
  · intro X hX
    exact ⟨dmStackProperIdentity X hX, chowProperPushforward_id K k hX⟩
  · intro X Y Z hX hY hZ p q hp hq
    exact ⟨dmStackProperComposition hX hY hZ p q hp hq,
      chowProperPushforward_comp K k hX hY hZ p q hp hq⟩

end HodgeAtoms.Stack
