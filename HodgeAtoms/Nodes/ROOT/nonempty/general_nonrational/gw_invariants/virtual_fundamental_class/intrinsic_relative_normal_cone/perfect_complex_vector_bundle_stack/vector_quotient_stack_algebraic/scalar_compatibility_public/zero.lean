module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.scalar_multiplication
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.zero_morphism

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
/-- Compatibility of a chosen scalar-zero comparison with the canonical zero pushforward and Picard
unit. The canonical isomorphism from the pushforward along zero to the constant functor at the
trivial object is the one sending the class of every section to the zero section.

This is a predicate on the chosen `χ 0` and `zero : scalar 0 ≅ 𝟙_ D`; it does not assert that
arbitrary choices satisfy the displayed equation. -/
@[blueprint "HodgeAtoms.Stack.QuotientScalarOperationComparison.zero"]
def QuotientScalarOperationComparison.zero
    (m : letI : MonoidalCategory (FibreQuotient U) := QuotientMonoidal; F.Monoidal)
    (zero : scalar 0 ≅ 𝟙_ (D ⥤ D)) : Prop :=
  letI : MonoidalCategory (FibreQuotient U) := QuotientMonoidal
  letI := m
  let dU := (J.overPullback AddCommGrpCat U).map Differential
  let trivial := trivialQuotientObject_exists J _ _ Differential U 0
  let picard := abelianQuotientStack_picardStructure J _ _ Differential
  let spec := (picard.choose_spec.choose_spec.choose_spec.1 U).2.2.2.1
  ∃ (eq : (ScalarPushforward 0) = QuotientObject.pushforward (0 : _ ⟶ _) (0 : _ ⟶ _)
      (by simp : dU ≫ 0 = 0 ≫ dU))
    (κ : QuotientObject.pushforward (J := J.over U) (0 : _ ⟶ _) (0 : _ ⟶ _)
        (by simp : dU ≫ 0 = 0 ≫ dU) ≅ (Functor.const _).obj trivial.choose)
    (z : trivial.choose ≅ 𝟙_ (FibreQuotient U)),
    (∀ (x : FibreQuotient U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (κ.hom.app x).toIso.hom.hom.hom.app (op W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (0 : ((ForgetModule).obj M₀).over U ⟶ ((ForgetModule).obj M₀).over U))).hom.app
              (op W) p) =
        trivial.choose_spec.choose.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((ForgetModule).obj M₀).over U) (op W)
            (Multiplicative.ofAdd 0))) ∧
    z.hom.toIso = trivial.choose_spec.choose.symm ≪≫ spec.choose.iso ∧
    ∀ x : D, (χ 0).hom.app x ≫ (eqToIso eq ≪≫ κ).hom.app (F.obj x) ≫ z.hom =
      F.map (zero.hom.app x) ≫ Functor.OplaxMonoidal.η F


end


end QuotientScalarOperations


end HodgeAtoms.Stack
