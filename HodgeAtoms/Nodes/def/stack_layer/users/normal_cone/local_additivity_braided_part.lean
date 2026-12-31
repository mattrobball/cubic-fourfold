module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor

import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.local_additivity_braided_part_monoidal_comparison
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.local_additivity_braided_part_braiding_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

@[blueprint "def.stack_layer.users.normal_cone.local_additivity.braided_part"]
theorem QuotientObject.pushforward_local_additive_braided_part
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    (φ₀ ψ₀ : A.over U ⟶ A'.over U) (φ₁ ψ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (comm' : ((J.overPullback AddCommGrpCat U).map d) ≫ ψ₁ =
      ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d')) :
    let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
    let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
    let μ := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A B d)))
    let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
    let S' := Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d'))
    let μ' := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d')))
    letI := M U; letI := M' U; letI := S U; letI := S' U
    (∃ F : (QuotientObject.pushforward φ₀ φ₁ comm).Braided,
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
              (μ U x y W p q)) := by
  classical
  let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
  let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
  let μ := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A B d)))
  let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
  let S' := Classical.choose (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d'))
  let μ' := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d')))
  letI := M U; letI := M' U; letI := S U; letI := S' U
  obtain ⟨m, hm⟩ :=
    QuotientObject.pushforward_local_additive_monoidal_comparison U φ₀ φ₁ comm
  let G := QuotientObject.pushforward φ₀ φ₁ comm
  letI : G.Monoidal := m
  obtain ⟨F, hF⟩ :=
    QuotientObject.pushforward_local_additive_braiding_compatibility
      U φ₀ φ₁ comm m hm
  have h2 : F.toLaxBraided.toLaxMonoidal = F.toMonoidal.toLaxMonoidal := rfl
  have h3 : F.toMonoidal.toLaxMonoidal = m.toLaxMonoidal := by rw [hF]
  refine ⟨F, ?_⟩
  intro x y W p q ν ν'
  rw [h2, h3]
  exact hm x y W p q ν ν'

end HodgeAtoms.Stack
