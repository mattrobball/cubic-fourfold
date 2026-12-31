module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard.data
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_functor

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard.data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data.api

public noncomputable section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

/-- The quotient Picard stack of a morphism of modules carries the coherent
structure-sheaf action given by pushforward along scalar multiplication. -/
@[blueprint "module_quotient_linear_picard"]
theorem moduleQuotient_linearPicard
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {M N : SheafOfModules.{w} (ringCatSheaf O)} (d : M ⟶ N) :
    let forget := SheafOfModules.toSheaf (ringCatSheaf O)
    let A := forget.obj M
    let B := forget.obj N
    let δ := forget.map d
    ∃ L : StructureSheafLinearPicardStack J O (abelianQuotientStack J A B δ),
      L = quotientPicardLinear O d ∧
      ∀ (U : C) (s : O.obj.obj (op U)),
        let dU := (J.overPullback AddCommGrpCat U).map δ
        let s₀ := _root_.SheafOfModules.sliceSMul M U s
        let s₁ := _root_.SheafOfModules.sliceSMul N U s
        ∃ comm : dU ≫ s₁ = s₀ ≫ dU,
          Nonempty (L.scalar U s ≅ QuotientObject.pushforward (J := J.over U) s₀ s₁ comm) := by
  refine ⟨quotientPicardLinear O d, rfl, fun U s => ⟨sliceSMul_comm d U s, ?_⟩⟩
  exact ⟨(quotientPicardLinear_scalar_iso O d U s).some ≪≫
    eqToIso (moduleScalar_eq_pushforward d U s)⟩

end HodgeAtoms.Stack
