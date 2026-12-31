module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_isomorphism

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_additivity.unit_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_additivity.tensor_compatibility

/-!
# The homotopy isomorphism is monoidal

For morphisms `d : A ⟶ B`, `d' : A' ⟶ B'` of sheaves of abelian groups, an object `U`, chain maps
`φ, ψ` between the restrictions of `d` and `d'` to `C/U` and a homotopy `k` from `φ` to `ψ`: with
the symmetric monoidal structures chosen by `abelianQuotientStack_picardStructure` and the braided
monoidal structures on `h(φ)` and `h(ψ)` chosen by `QuotientObject.pushforward_local_additive`,
the natural isomorphism `θ_k : h(φ) ≅ h(ψ)` (`QuotientObject.homotopyIso`) is monoidal.

This restates, on TauCeti's torsors, the project's old `homotopy_additivity`.
-/

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- With the monoidal structures of `abelianQuotientStack_picardStructure` and
`QuotientObject.pushforward_local_additive`, `θ_k : h(φ) ⟶ h(ψ)` is a monoidal natural
transformation. -/
@[blueprint "def.stack_layer.users.normal_cone.homotopy_additivity"]
theorem QuotientObject.homotopy_additive {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    {φ₀ ψ₀ : A.over U ⟶ A'.over U} {φ₁ ψ₁ : B.over U ⟶ B'.over U}
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (comm' : ((J.overPullback AddCommGrpCat U).map d) ≫ ψ₁ =
      ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (k : B.over U ⟶ A'.over U)
    (hk₀ : ((J.overPullback AddCommGrpCat U).map d) ≫ k = ψ₀ - φ₀)
    (hk₁ : k ≫ ((J.overPullback AddCommGrpCat U).map d') = ψ₁ - φ₁) :
    let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
    let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
    let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
    let S' := Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d'))
    letI := M U; letI := M' U; letI := S U; letI := S' U
    letI := Classical.choose
      (QuotientObject.pushforward_local_additive (d := d) (d' := d') U φ₀ φ₀ φ₁ φ₁ comm comm).1
    letI := Classical.choose
      (QuotientObject.pushforward_local_additive (d := d) (d' := d') U ψ₀ ψ₀ ψ₁ ψ₁ comm' comm').1
    NatTrans.IsMonoidal (QuotientObject.homotopyIso comm comm' k hk₀ hk₁).hom := by
  let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
  let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
  let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
  let S' := Classical.choose (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d'))
  letI := M U; letI := M' U; letI := S U; letI := S' U
  letI := Classical.choose
    (QuotientObject.pushforward_local_additive (d := d) (d' := d') U φ₀ φ₀ φ₁ φ₁ comm comm).1
  letI := Classical.choose
    (QuotientObject.pushforward_local_additive (d := d) (d' := d') U ψ₀ ψ₀ ψ₁ ψ₁ comm' comm').1
  refine ⟨?_, ?_⟩
  · exact QuotientObject.homotopy_additive_unit_compatibility
      (d := d) (d' := d') U comm comm' k hk₀ hk₁
  · intro x y
    exact QuotientObject.homotopy_additive_tensor_compatibility
      (d := d) (d' := d') U comm comm' k hk₀ hk₁ x y

end HodgeAtoms.Stack
