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


variable [MonoidalCategory D]



set_option quotPrecheck false in
/-- Compatibility with composition of scalar pushforwards. -/
def QuotientScalarOperationComparison.mul
    (product : ∀ s t, scalar (s * t) ≅ scalar t ⋙ scalar s) : Prop :=
  let a := _root_.SheafOfModules.sliceSMul M₀ U
  let b := _root_.SheafOfModules.sliceSMul M₁ U
  ∀ (s t : O.obj.obj (op U)),
    ∃ eq : (ScalarPushforward (s * t)) =
        QuotientObject.pushforward (a t ≫ a s) (b t ≫ b s)
          (by rw [← Category.assoc, comm t, Category.assoc, comm s, Category.assoc]),
      let canonical := eqToIso eq ≪≫
        (QuotientObject.pushforward_coherence (J := J.over U)).choose_spec.choose
          (a t) (b t) (comm t) (a s) (b s) (comm s)
      ∀ x : D, (χ (s * t)).hom.app x ≫ canonical.hom.app (F.obj x) =
        F.map ((product s t).hom.app x) ≫ (χ s).hom.app ((scalar t).obj x) ≫
          (ScalarPushforward s).map ((χ t).hom.app x)


end


end QuotientScalarOperations


end HodgeAtoms.Stack
