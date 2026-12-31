module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility_public.add
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility_public.mul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility_public.zero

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





end

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the scalar action on a linear Picard stack with the module-induced
scalar pushforwards, along specified comparisons with the quotient fibres and restrictions. -/
def QuotientScalarCompatibility
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vD, uD}}
    (L : StructureSheafLinearPicardStack J O P)
    (F : ∀ U : C, P.obj ⟨op U⟩ ⥤ FibreQuotient U)
    (m : ∀ U : C,
      @Functor.Monoidal _ _ (L.monoidal U) _ _
        (quotientPicardMonoidal J (Arrow.mk Differential) ⟨op U⟩) (F U))
    (restriction : ∀ {U V : C} (f : V ⟶ U),
      (P.map f.op.toLoc).toFunctor ⋙ F V ≅
        F U ⋙ QuotientObject.pullbackFunctor J ((ForgetModule).obj M₀)
          ((ForgetModule).obj M₁) Differential f) : Prop :=
  ∃ comm : ∀ (U : C) (s : O.obj.obj (op U)),
      (J.overPullback AddCommGrpCat U).map Differential ≫ _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫ (J.overPullback AddCommGrpCat U).map Differential,
    let h (U : C) (s : O.obj.obj (op U)) :=
      QuotientObject.pushforward (J := J.over U)
        (_root_.SheafOfModules.sliceSMul M₀ U s)
        (_root_.SheafOfModules.sliceSMul M₁ U s) (comm U s)
    ∃ (χ : ∀ (U : C) (s : O.obj.obj (op U)), L.scalar U s ⋙ F U ≅ F U ⋙ h U s),
      (∀ (U : C) (s : O.obj.obj (op U)),
        letI := L.monoidal
        letI : ∀ U : C, MonoidalCategory (FibreQuotient U) :=
          fun U => quotientPicardMonoidal J (Arrow.mk Differential) ⟨op U⟩
        letI := m U
        letI := L.scalarMonoidal U s
        let a := _root_.SheafOfModules.sliceSMul M₀ U s
        let b := _root_.SheafOfModules.sliceSMul M₁ U s
        letI : (h U s).Monoidal :=
          (QuotientObject.pushforward_local_additive (d := Differential) (d' := Differential)
            U a a b b (comm U s) (comm U s)).1.choose.toMonoidal
        NatTrans.IsMonoidal (χ U s).hom) ∧
      (∀ U : C,
        letI := L.monoidal U
        QuotientScalarOperationComparison.one O hORing d U (comm U)
          (F U) (L.scalar U) (χ U) (L.scalarOne U) ∧
        QuotientScalarOperationComparison.zero O hORing d U (comm U)
          (F U) (L.scalar U) (χ U) (m U) (L.scalarZero U) ∧
        QuotientScalarOperationComparison.mul O hORing d U (comm U)
          (F U) (L.scalar U) (χ U) (L.scalarMul U) ∧
        QuotientScalarOperationComparison.add O hORing d U (comm U)
          (F U) (L.scalar U) (χ U) (m U) (L.scalarAdd U)) ∧
      ∀ {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U)),
        let r := O.obj.map f.op s
        let pf := QuotientObject.pullbackFunctor J ((ForgetModule).obj M₀)
          ((ForgetModule).obj M₁) Differential f
        let p₀f := (P.map f.op.toLoc).toFunctor
        ∃ e : h U s ⋙ pf ≅ pf ⋙ h V r,
          (∀ (x : FibreQuotient U) (W : Over V)
              (p : x.torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
            let y := pf.obj x
            let source := ((abelianSheafToGrpSheaf (J.over V)).map
              (_root_.SheafOfModules.sliceSMul M₀ V r))
            let target := ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M₀ U s))
            (e.inv.app x).toIso.hom.hom.hom.app (op W)
                ((y.torsor.toMap source).hom.app (op W) p) =
              (x.torsor.toMap target).hom.app (op ((Over.map f).obj W)) p) ∧
          ∀ x : P.obj ⟨op U⟩,
            let t := O.obj.map f.op s
            let ρ := (restriction f).hom
            (F V).map ((L.scalarRestriction f s).hom.app x) ≫
                (χ V t).hom.app (p₀f.obj x) ≫ (h V t).map (ρ.app x) =
              ρ.app ((L.scalar U s).obj x) ≫
                pf.map ((χ U s).hom.app x) ≫ e.hom.app ((F U).obj x)

end QuotientScalarOperations


end HodgeAtoms.Stack
