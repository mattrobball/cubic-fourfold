module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.sliceContractedSection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.sliceContractedSymmetric

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity_braided_part_monoidal_comparison

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- For every pair of quotient objects, slice object, torsor sections, and target coefficients,
  the tensor comparison evaluates on the two coefficient-twisted pushforward sections as the
  sum-coefficient twist of the canonical pushforward of the source contracted-product section. -/
@[blueprint "def.stack_layer.users.normal_cone.local_additivity.monoidal_contracted"]
theorem QuotientObject.pushforward_local_additive_monoidal_contracted
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    (φ₀ : A.over U ⟶ A'.over U) (φ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d')) :
    let M := fun U => sliceContractedMonoidal J A B d U
    let S := fun U => sliceContractedSymmetric J A B d U
    let μ := fun U => sliceContractedSection J A B d U
    let M' := fun U => sliceContractedMonoidal J A' B' d' U
    let S' := fun U => sliceContractedSymmetric J A' B' d' U
    let μ' := fun U => sliceContractedSection J A' B' d' U
    letI := M U; letI := M' U; letI := S U; letI := S' U
    ∃ F : (QuotientObject.pushforward φ₀ φ₁ comm).Monoidal,
      letI := F
      ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
        (ν ν' : (A'.over U).obj.obj (op W)),
        (Functor.LaxMonoidal.μ (QuotientObject.pushforward φ₀ φ₁ comm) x y).toIso.hom.hom.hom.app
            (op W)
            (μ' U _ _ W
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν) •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν') •
                (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) q)) =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
            ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
              (μ U x y W p q) := by
  letI := sliceContractedMonoidal J A B d U
  letI := sliceContractedMonoidal J A' B' d' U
  obtain ⟨hs, _, tensorMap⟩ := contractedProductSliceLaws J A B d U
  obtain ⟨ht, universal, tensorMap'⟩ := contractedProductSliceLaws J A' B' d' U
  exact QuotientObject.pushforward_monoidal_of_section_laws U φ₀ φ₁ comm
    (sliceContractedSection J A B d U)
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 tensorMap
    (sliceContractedSection J A' B' d' U)
    ht.2.1 ht.2.2.1 universal ht.2.2.2.1 ht.2.2.2.2.1 tensorMap'

end HodgeAtoms.Stack
