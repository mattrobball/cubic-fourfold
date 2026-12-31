module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity_braided_part
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity_sum_part
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSection

/-!
# Local additivity of the functors `h(φ)` on fibres

For morphisms `d : A ⟶ B`, `d' : A' ⟶ B'` of sheaves of abelian groups, an object `U` of the site
and chain maps `φ`, `ψ` between the restrictions of `d` and `d'` to `C/U`, with the symmetric
monoidal structures (contracted products, section maps `μ`, `μ'`) of
`abelianQuotientStack_picardStructure` on `[B/A](U)` and `[B'/A'](U)`:

* `h(φ)` is braided monoidal, its tensor comparison sending `μ'(ν • [p, 0], ν' • [q, 0])` to
  `(ν + ν') • [μ(p, q), 0]`;
* `h(φ + ψ) ≅ (x ↦ h(φ) x ⊗ h(ψ) x)`, with inverse sending `μ'(ν • [p, 0], ν' • [p, 0])` to
  `(ν + ν') • [p, 0]`.

This restates, on TauCeti's torsors, the project's old `local_additivity` (there the push-forwards
were presheaves of anti-equivariant maps and the formulas read `μ(p, q) ↦ s(p) + t(q)` and
`p ↦ s(p) + t(p)`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- With the Picard structures of `abelianQuotientStack_picardStructure`, the functor `h(φ)` on
`U`-fibres is braided monoidal with tensor comparison `μ'([p, ν], [q, ν']) ↦ [μ(p, q), ν + ν']`,
and `h(φ + ψ) ≅ h(φ) ⊗ h(ψ)` pointwise, with inverse `μ'([p, ν], [p, ν']) ↦ [p, ν + ν']`. -/
@[blueprint "def.stack_layer.users.normal_cone.local_additivity"]
theorem QuotientObject.pushforward_local_additive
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
    let μ := fun U => quotientPicardSection J A B d U
    let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
    let S' := Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d'))
    let μ' := fun U => quotientPicardSection J A' B' d' U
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
              (μ U x y W p q)) ∧
    (∃ e : QuotientObject.pushforward (φ₀ + ψ₀) (φ₁ + ψ₁)
          (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']) ≅
        (QuotientObject.pushforward φ₀ φ₁ comm).prod'
          (QuotientObject.pushforward ψ₀ ψ₁ comm') ⋙
          tensor (sliceQuotientObjects J A' B' d' U),
      ∀ (x : sliceQuotientObjects J A B d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
        (ν ν' : (A'.over U).obj.obj (op W)),
        (e.inv.app x).toIso.hom.hom.hom.app (op W)
            (μ' U _ _ W
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν) •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν') •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p)) =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app (op W)
              p) := by
  have h1 := QuotientObject.pushforward_local_additive_braided_part U φ₀ ψ₀ φ₁ ψ₁ comm comm'
  have h2 := QuotientObject.pushforward_local_additive_sum_part U φ₀ ψ₀ φ₁ ψ₁ comm comm'
  simpa only [quotientPicardSection_eq_choose] using And.intro h1 h2

end HodgeAtoms.Stack
