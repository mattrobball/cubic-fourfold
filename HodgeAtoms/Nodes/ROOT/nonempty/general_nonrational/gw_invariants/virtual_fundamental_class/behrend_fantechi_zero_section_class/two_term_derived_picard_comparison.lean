module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_derived_complex
public import Mathlib.Algebra.Homology.Double
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.derived_picard_slice_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward

public noncomputable section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w t

set_option quotPrecheck false in
local notation "twoTerm(" J ", " d ")" =>
  (letI : HasZeroMorphisms (Sheaf J AddCommGrpCat) := @Preadditive.preadditiveHasZeroMorphisms _ _
     (inferInstance : Abelian (Sheaf J AddCommGrpCat)).toPreadditive
   HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d (by decide))

/-- The two additive quotient pushforwards form a commuting triangle of stacks. -/
def quotientRoofCommutes {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {W D E : Arrow (Sheaf J AddCommGrpCat.{w})} (l : W ⟶ D) (r : W ⟶ E)
    (f : (PicardStackDiagram.ofArrow J D).Hom (PicardStackDiagram.ofArrow J E)
      (quotientPicardRestriction J D) (quotientPicardRestriction J E)) : Prop :=
  let left := (existsAdditiveQuotientPushforward J l).choose
  let right := (existsAdditiveQuotientPushforward J r).choose
  ∃ Γ : Pseudofunctor.StrongTrans.Modification
      (left.comp f).toStrongTrans right.toStrongTrans,
    ∀ X, IsIso (Γ.app X)

/-- The Picard comparison obtained by transporting the presentation along its specified
derived isomorphism, with the canonical cokernel and kernel coordinates in degrees 0 and 1. -/
@[blueprint "two_term_derived_picard_comparison"]
def IsTwoTermDerivedPicardComparison {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A D : Sheaf J AddCommGrpCat.{w}} (δ : A ⟶ D)
    (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    (i : DerivedCategory.Q.obj twoTerm(J, δ) ≅ P)
    (comparison : abelianQuotientStack J A D δ ⟶ picardStackOfDerivedComplex J P) : Prop := by
  let Ab := Sheaf J AddCommGrpCat.{w}
  let Q := DerivedCategory.Q (C := Ab)
  let K := twoTerm(J, δ)
  let K₀ := HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) δ (by decide)
  let tr := transportedGoodTruncationArrow (A := Ab)
    (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian Ab).toPreadditive)
  let m := i.hom ≫ (Q.objObjPreimageIso P).inv
  exact ∃ (W : @CochainComplex Ab _ (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian Ab).toPreadditive) ℤ _ _) (l : W ⟶ K) (r : W ⟶ Q.objPreimage P)
    (e : Arrow.mk δ ≅ tr.obj K),
    IsIso (Q.map l) ∧ Q.map l ≫ m = Q.map r ∧
    HEq e.hom.left ((HomologicalComplex.doubleXIso₀ (i₀ := (0 : ℤ)) (i₁ := 1) δ (by decide) :
      K₀.X 0 ≅ A).inv ≫ cokernel.π (K₀.d (-1) 0)) ∧
    HEq e.inv.right (kernel.ι (K₀.d 1 2) ≫
      (HomologicalComplex.doubleXIso₁ (i₀ := (0 : ℤ)) (i₁ := 1) δ (by decide) (by decide) : K₀.X 1 ≅ D).hom) ∧
    ∃ f : (PicardStackDiagram.ofArrow J (Arrow.mk δ)).Hom
        (PicardStackDiagram.ofArrow J (tr.obj (Q.objPreimage P)))
        (quotientPicardRestriction J (Arrow.mk δ))
        (quotientPicardRestriction J (tr.obj (Q.objPreimage P))),
      HEq f.toStrongTrans comparison ∧
        quotientRoofCommutes J (tr.map l ≫ e.inv) (tr.map r) f

end HodgeAtoms.Stack
