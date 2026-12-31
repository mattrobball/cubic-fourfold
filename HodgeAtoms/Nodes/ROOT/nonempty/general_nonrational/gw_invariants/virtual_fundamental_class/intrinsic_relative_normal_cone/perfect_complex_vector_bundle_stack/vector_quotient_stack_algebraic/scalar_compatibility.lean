module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.scalar_multiplication
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w w' uD vD

section QuotientScalarOperations

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w})
  (hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
  {M₀ M₁ : SheafOfModules.{w} (⟨_, hORing⟩ : Sheaf J RingCat.{w})}
  (d : M₀ ⟶ M₁)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

set_option hygiene false in
local notation "ForgetModule" => (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w}))

set_option hygiene false in
local notation "Differential" => ((ForgetModule).map d)

set_option hygiene false in
local notation "FibreQuotient" U => sliceQuotientObjects J ((ForgetModule).obj M₀)
  ((ForgetModule).obj M₁) Differential U

set_option hygiene false in
local notation "ScalarPushforward" s => QuotientObject.pushforward (J := J.over U)
  (_root_.SheafOfModules.sliceSMul M₀ U s)
  (_root_.SheafOfModules.sliceSMul M₁ U s) (comm s)

section

variable {D : Type uD} [Category.{vD} D]
    (U : C)
    (comm : ∀ s : O.obj.obj (op U),
      (J.overPullback AddCommGrpCat U).map Differential ≫ _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫ (J.overPullback AddCommGrpCat U).map Differential)
    (F : D ⥤ FibreQuotient U)
    (scalar : O.obj.obj (op U) → D ⥤ D)
    (χ : ∀ s, scalar s ⋙ F ≅ F ⋙ ScalarPushforward s)

set_option quotPrecheck false in
/-- Compatibility of the chosen scalar-operation isomorphism with the identity
comparison of the scalar pushforward.

The quotient category is `FibreQuotient U`, the scalar pushforward is
`ScalarPushforward s`, and `χ s : scalar s ⋙ F ≅ F ⋙ ScalarPushforward s` is the
chosen scalar-operation comparison.  For scalar `1`, `identityUnit` identifies
`scalar 1` with `𝟭 D`.  The predicate requires the chosen `χ 1` to equal
`F.map (identityUnit.hom.app x)` after composition with the canonical quotient
identity comparison. -/
def QuotientScalarOperationComparison.one (identityUnit : scalar 1 ≅ 𝟭 D) : Prop :=
  let dU := (J.overPullback AddCommGrpCat U).map Differential
  ∃ eq : (ScalarPushforward 1) = QuotientObject.pushforward (𝟙 _) (𝟙 _)
      (by simp : dU ≫ 𝟙 _ = 𝟙 _ ≫ dU),
    let canonical := eqToIso eq ≪≫
      (QuotientObject.pushforward_coherence (J := J.over U)).choose dU
    ∀ x : D, (χ 1).hom.app x ≫ canonical.hom.app (F.obj x) =
      F.map (identityUnit.hom.app x)






end


end QuotientScalarOperations


end HodgeAtoms.Stack
