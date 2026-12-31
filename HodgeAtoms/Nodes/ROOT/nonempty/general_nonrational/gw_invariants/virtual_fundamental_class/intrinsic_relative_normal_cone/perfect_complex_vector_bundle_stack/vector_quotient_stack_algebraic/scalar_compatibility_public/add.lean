module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.scalar_multiplication
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity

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

set_option hygiene false in
local notation "QuotientMonoidal" => quotientPicardMonoidal J (Arrow.mk Differential) ⟨op U⟩



set_option quotPrecheck false in
/-- Compatibility of the chosen scalar-operation comparisons with addition.

`χ s : scalar s ⋙ F ≅ F ⋙ ScalarPushforward s` is the chosen comparison for
scalar `s`, and `sum s t : scalar (s + t) ≅ scalar s ⊗ scalar t` is the chosen
identification for sums. The predicate holds precisely when the chosen
`χ (s + t)` agrees with the composite formed from `sum s t`, the monoidal
structure of `F`, and the canonical local-additivity isomorphism for quotient
pushforwards.

This is a condition on the chosen isomorphisms, not a claim that every choice
of `χ` or `sum` satisfies the equation. -/
def QuotientScalarOperationComparison.add
    (m : letI : MonoidalCategory (FibreQuotient U) := QuotientMonoidal; F.Monoidal)
    (sum : ∀ s t, scalar (s + t) ≅ scalar s ⊗ scalar t) : Prop :=
  letI : MonoidalCategory (FibreQuotient U) := QuotientMonoidal
  letI := m
  let a := _root_.SheafOfModules.sliceSMul M₀ U
  let b := _root_.SheafOfModules.sliceSMul M₁ U
  ∀ (s t : O.obj.obj (op U)),
    ∃ eq : (ScalarPushforward (s + t)) =
        QuotientObject.pushforward (a s + a t) (b s + b t)
          (by rw [Preadditive.comp_add, Preadditive.add_comp, comm s, comm t]),
      let canonical := eqToIso eq ≪≫
        (QuotientObject.pushforward_local_additive (d := Differential) (d' := Differential)
          U (a s) (a t) (b s) (b t) (comm s) (comm t)).2.choose
      ∀ x : D, (χ (s + t)).hom.app x ≫ canonical.hom.app (F.obj x) =
        F.map ((sum s t).hom.app x) ≫
          Functor.OplaxMonoidal.δ F ((scalar s).obj x) ((scalar t).obj x) ≫
          ((χ s).hom.app x ⊗ₘ (χ t).hom.app x)

end


end QuotientScalarOperations


end HodgeAtoms.Stack
