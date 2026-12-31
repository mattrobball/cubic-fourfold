module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
public import Mathlib.CategoryTheory.Monoidal.Category
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.sliceQuotientObjects

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- Any two natural isomorphisms `h(φ + ψ) ≅ (x ↦ h(φ) x ⊗ h(ψ) x)` on `U`-fibres whose inverses
agree on `μ'([p, 0]_φ, [p, 0]_ψ)` for every object `x` and local section `p` of `x` are equal. -/
@[blueprint "pushforward_local_additive_sum_unique"]
theorem QuotientObject.pushforward_local_additive_sum_unique
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    [HasWeakSheafify (J.over U) (Type w)]
    [(J.over U).WEqualsLocallyBijective (Type w)]
    [MonoidalCategory (sliceQuotientObjects J A' B' d' U)]
    (μ' : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (φ₀ ψ₀ : A.over U ⟶ A'.over U) (φ₁ ψ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (comm' : ((J.overPullback AddCommGrpCat U).map d) ≫ ψ₁ =
      ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (e₁ e₂ : QuotientObject.pushforward (φ₀ + ψ₀) (φ₁ + ψ₁)
          (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']) ≅
        (QuotientObject.pushforward φ₀ φ₁ comm).prod'
          (QuotientObject.pushforward ψ₀ ψ₁ comm') ⋙
          tensor (sliceQuotientObjects J A' B' d' U))
    (h : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (e₁.inv.app x).toIso.hom.hom.hom.app (op W)
          (μ' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p)) =
        (e₂.inv.app x).toIso.hom.hom.hom.app (op W)
          (μ' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p))) :
    e₁ = e₂ := by
  have hinv : e₁.inv = e₂.inv := by
    ext x : 2
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext W r
    apply (((QuotientObject.pushforward (φ₀ + ψ₀) (φ₁ + ψ₁)
      (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])).obj x).torsor.sheaf.property.isSheafFor
      _ (x.torsor.coversTop W.unop)).isSeparatedFor.ext
    rintro Z k ⟨⟨X, ⟨p₀⟩⟩, ⟨i⟩⟩
    change ((QuotientObject.pushforward (φ₀ + ψ₀) (φ₁ + ψ₁) _).obj x).torsor.sheaf.obj.map k.op
        ((e₁.inv.app x).toIso.hom.hom.hom.app W r) =
      ((QuotientObject.pushforward (φ₀ + ψ₀) (φ₁ + ψ₁) _).obj x).torsor.sheaf.obj.map k.op
        ((e₂.inv.app x).toIso.hom.hom.hom.app W r)
    rw [← (e₁.inv.app x).toIso.hom.hom.hom.naturality_apply,
      ← (e₂.inv.app x).toIso.hom.hom.hom.naturality_apply]
    let p : x.torsor.sheaf.obj.obj (op Z) := x.torsor.sheaf.obj.map i.op p₀
    let q := μ' ((QuotientObject.pushforward φ₀ φ₁ comm).obj x)
      ((QuotientObject.pushforward ψ₀ ψ₁ comm').obj x) Z
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op Z) p)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op Z) p)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op Z)) q
      ((((QuotientObject.pushforward φ₀ φ₁ comm).prod' (QuotientObject.pushforward ψ₀ ψ₁ comm') ⋙
        tensor (sliceQuotientObjects J A' B' d' U)).obj x).torsor.sheaf.obj.map k.op r)
    rw [← hg, (e₁.inv.app x).toIso.hom.map_smul, (e₂.inv.app x).toIso.hom.map_smul]
    exact congrArg (g • ·) (h x Z p)
  have hhom : e₁.hom = e₂.hom := by
    calc
      e₁.hom = e₁.hom ≫ (e₂.inv ≫ e₂.hom) := by rw [e₂.inv_hom_id, Category.comp_id]
      _ = (e₁.hom ≫ e₁.inv) ≫ e₂.hom := by rw [← hinv, Category.assoc]
      _ = e₂.hom := by rw [e₁.hom_inv_id, Category.id_comp]
  exact Iso.ext hhom

end HodgeAtoms.Stack
