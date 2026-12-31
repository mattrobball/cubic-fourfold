module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.sliceContractedSection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.sliceContractedSymmetric

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

@[blueprint "def.stack_layer.users.normal_cone.local_additivity.tensor_contracted"]
theorem QuotientObject.pushforward_local_additive_tensor_contracted
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    (φ₀ ψ₀ : A.over U ⟶ A'.over U) (φ₁ ψ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (comm' : ((J.overPullback AddCommGrpCat U).map d) ≫ ψ₁ =
      ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (x y : QuotientObject (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat U).map d))
    (α : x ⟶ y) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    let M' := fun U => sliceContractedMonoidal J A' B' d' U
    let S' := fun U => sliceContractedSymmetric J A' B' d' U
    let μ' := fun U => sliceContractedSection J A' B' d' U
    letI := M' U
    letI := S' U
    let xφ := (QuotientObject.pushforward φ₀ φ₁ comm).obj x
    let yφ := (QuotientObject.pushforward φ₀ φ₁ comm).obj y
    let xψ := (QuotientObject.pushforward ψ₀ ψ₁ comm').obj x
    let yψ := (QuotientObject.pushforward ψ₀ ψ₁ comm').obj y
    let hφ := (QuotientObject.pushforward φ₀ φ₁ comm).map α
    let hψ := (QuotientObject.pushforward ψ₀ ψ₁ comm').map α
    let qφX := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)
    let qψX := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)
    let G := (QuotientObject.pushforward φ₀ φ₁ comm).prod'
      (QuotientObject.pushforward ψ₀ ψ₁ comm') ⋙
      tensor (sliceQuotientObjects J A' B' d' U)
    (G.map α).toIso.hom.hom.hom.app (op W)
        (μ' U xφ xψ W (qφX.hom.app (op W) p) (qψX.hom.app (op W) p)) =
      μ' U yφ yψ W
        (hφ.toIso.hom.hom.hom.app (op W) (qφX.hom.app (op W) p))
        (hψ.toIso.hom.hom.hom.app (op W) (qψX.hom.app (op W) p)) := by
  classical
  let M' := fun U => sliceContractedMonoidal J A' B' d' U
  let S' := fun U => sliceContractedSymmetric J A' B' d' U
  let μ' := fun U => sliceContractedSection J A' B' d' U
  letI := M' U
  letI := S' U
  let xφ := (QuotientObject.pushforward φ₀ φ₁ comm).obj x
  let yφ := (QuotientObject.pushforward φ₀ φ₁ comm).obj y
  let xψ := (QuotientObject.pushforward ψ₀ ψ₁ comm').obj x
  let yψ := (QuotientObject.pushforward ψ₀ ψ₁ comm').obj y
  let hφ := (QuotientObject.pushforward φ₀ φ₁ comm).map α
  let hψ := (QuotientObject.pushforward ψ₀ ψ₁ comm').map α
  let qφX := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)
  let qψX := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)
  let G := (QuotientObject.pushforward φ₀ φ₁ comm).prod'
    (QuotientObject.pushforward ψ₀ ψ₁ comm') ⋙
    tensor (sliceQuotientObjects J A' B' d' U)
  obtain ⟨_, _, hTensorMap⟩ := contractedProductSliceLaws J A' B' d' U
  exact hTensorMap hφ hψ W (qφX.hom.app (op W) p) (qψX.hom.app (op W) p)

end HodgeAtoms.Stack
