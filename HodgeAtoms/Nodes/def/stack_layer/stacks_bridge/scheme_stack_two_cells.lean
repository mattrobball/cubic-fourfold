module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Stacks.ProperAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactPointRepresentative
import StacksFrontier.CategoryTheory.TwoFibreProduct.BasedCategoryLifting
import StacksFrontier.AlgebraicGeometry.Stacks.ClosedSubsetSeparationAlgebraicStack

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Two 1-morphisms `a b : t ⟶ P.pt` into a 2-fibre product `P` of `f : x ⟶ z` and
`g : y ⟶ z` in a bicategory are isomorphic exactly when their two projections are, provided the
2-cells between 1-morphisms `t ⟶ z` are unique (so the compatibility of the two isomorphisms
with the filler of `P` holds automatically). -/
@[blueprint "def.stack_layer.stacks_bridge.scheme_stack_two_cells"]
theorem nonempty_iso_iff_of_isTwoFibreProduct {𝒞 : Type*} [Bicategory 𝒞] {x y z : 𝒞}
    {f : x ⟶ z} {g : y ⟶ z} (P : Stacks.CategoryTheory.Bicategory.TwoCommSq f g) (hP : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct P)
    {t : 𝒞} (hthin : ∀ {φ ψ : t ⟶ z} (e e' : φ ⟶ ψ), e = e') (a b : t ⟶ P.pt) :
    Nonempty (a ≅ b) ↔ Nonempty (a ≫ P.fst ≅ b ≫ P.fst) ∧ Nonempty (a ≫ P.snd ≅ b ≫ P.snd) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨CategoryTheory.Bicategory.whiskerRightIso e P.fst⟩,
      ⟨CategoryTheory.Bicategory.whiskerRightIso e P.snd⟩⟩
  · rintro ⟨⟨α⟩, ⟨β⟩⟩
    let Q : Stacks.CategoryTheory.Bicategory.TwoCommSq f g :=
      { pt := t
        fst := b ≫ P.fst
        snd := b ≫ P.snd
        iso := CategoryTheory.Bicategory.associator b P.fst f ≪≫
          CategoryTheory.Bicategory.whiskerLeftIso b P.iso ≪≫
          (CategoryTheory.Bicategory.associator b P.snd g).symm }
    let Fb : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom Q P :=
      { hom := b
        isoFst := Iso.refl _
        isoSnd := Iso.refl _
        compat := hthin _ _ }
    let Fa : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom Q P :=
      { hom := a
        isoFst := α.symm
        isoSnd := β.symm
        compat := hthin _ _ }
    obtain ⟨θ, -, -⟩ := Stacks.CategoryTheory.Bicategory.twoFibreProductPreHom_rel hP Fa Fb
    exact ⟨θ⟩

/-- 2-cells between 1-morphisms into the algebraic stack of a site object are unique: the
category of `V` is faithful over the site. -/
theorem schemeStack_twoCell_ext (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒯 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS} {V : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    {φ ψ : 𝒯 ⟶ Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS V} (e e' : φ ⟶ ψ) : e = e' := by
  apply Bicategory.InducedBicategory.hom₂_ext
  apply Bicategory.InducedBicategory.hom₂_ext
  have hfaith : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.p.Faithful :=
    inferInstanceAs (Over.forget V).Faithful
  refine BasedNatTrans.ext _ _ ?_
  ext a
  refine hfaith.map_injective ?_
  rw [IsHomLift.fac' (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.p (𝟙 (𝒯.val.val.p.obj a))
      (e.hom.hom.toNatTrans.app a),
    IsHomLift.fac' (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.p (𝟙 (𝒯.val.val.p.obj a))
      (e'.hom.hom.toNatTrans.app a)]

/-- Two morphisms `t₁ t₂ : T ⟶ V` of the big fppf site give 2-isomorphic 1-morphisms of algebraic
stacks `h_T ⟶ h_V` exactly when they are equal. -/
theorem nonempty_schemeStackMap_iso_iff (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {T V : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (t₁ t₂ : T ⟶ V) :
    Nonempty (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₁ ≅
        Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₂) ↔ t₁ = t₂ := by
  constructor
  · rintro ⟨e⟩
    exact Stacks.AlgebraicGeometry.Stack.eq_of_iso_schemeStackMap B S hS e
  · intro h
    subst h
    exact ⟨Iso.refl _⟩

end HodgeAtoms.Stack.StacksBridge
