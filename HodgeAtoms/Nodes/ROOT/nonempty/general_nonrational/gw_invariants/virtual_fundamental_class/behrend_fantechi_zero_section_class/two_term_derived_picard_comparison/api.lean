module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison

/-!
# The roof of a two-term derived Picard comparison

The data behind the commutation of a roof of quotient stacks and behind the comparison of a
two-term presentation with a derived Picard stack.
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w t

/-- When a roof of maps of arrows commutes with a map of quotient stacks, the additive pushforwards
along its legs form a triangle with this map. -/
theorem quotientRoofCommutes.exists_pushforwards {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {W D E : Arrow (Sheaf J AddCommGrpCat.{w})} {l : W ⟶ D} {r : W ⟶ E}
    {f : (PicardStackDiagram.ofArrow J D).Hom (PicardStackDiagram.ofArrow J E)
      (quotientPicardRestriction J D) (quotientPicardRestriction J E)}
    (h : quotientRoofCommutes J l r f) :
    ∃ (left : (PicardStackDiagram.ofArrow J W).Hom (PicardStackDiagram.ofArrow J D)
        (quotientPicardRestriction J W) (quotientPicardRestriction J D))
      (right : (PicardStackDiagram.ofArrow J W).Hom (PicardStackDiagram.ofArrow J E)
        (quotientPicardRestriction J W) (quotientPicardRestriction J E)),
      IsAdditiveQuotientPushforward J l left ∧ IsAdditiveQuotientPushforward J r right ∧
      ∃ Γ : Pseudofunctor.StrongTrans.Modification (left.comp f).toStrongTrans right.toStrongTrans,
        ∀ X, IsIso (Γ.app X) :=
  ⟨_, _, (existsAdditiveQuotientPushforward J l).choose_spec,
    (existsAdditiveQuotientPushforward J r).choose_spec, h⟩

/-- The roof of maps of complexes behind the comparison of a two-term presentation with a derived
Picard stack. -/
theorem IsTwoTermDerivedPicardComparison.exists_roof {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}] [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A D : Sheaf J AddCommGrpCat.{w}} {δ : A ⟶ D}
    {P : DerivedCategory (Sheaf J AddCommGrpCat.{w})}
    {i : DerivedCategory.Q.obj (@HomologicalComplex.double (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) _ A D δ ℤ
        (ComplexShape.up ℤ) 0 1 (by decide)) ≅ P}
    {comparison : abelianQuotientStack J A D δ ⟶ picardStackOfDerivedComplex J P}
    (h : IsTwoTermDerivedPicardComparison J δ P i comparison) :
    let Ab := Sheaf J AddCommGrpCat.{w}
    let Q := DerivedCategory.Q (C := Ab)
    let K := @HomologicalComplex.double (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) _ A D δ ℤ
        (ComplexShape.up ℤ) 0 1 (by decide)
    let K₀ := HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) δ (by decide)
    let tr := transportedGoodTruncationArrow (A := Ab)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian Ab).toPreadditive)
    ∃ (W : @CochainComplex Ab _ (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian Ab).toPreadditive) ℤ _ _) (l : W ⟶ K) (r : W ⟶ Q.objPreimage P)
      (e : Arrow.mk δ ≅ tr.obj K)
      (f : (PicardStackDiagram.ofArrow J (Arrow.mk δ)).Hom
        (PicardStackDiagram.ofArrow J (tr.obj (Q.objPreimage P)))
        (quotientPicardRestriction J (Arrow.mk δ))
        (quotientPicardRestriction J (tr.obj (Q.objPreimage P)))),
      IsIso (Q.map l) ∧ Q.map l ≫ i.hom ≫ (Q.objObjPreimageIso P).inv = Q.map r ∧
      HEq e.inv.right (kernel.ι (K₀.d 1 2) ≫
        (HomologicalComplex.doubleXIso₁ (i₀ := (0 : ℤ)) (i₁ := 1) δ (by decide) (by decide) :
          K₀.X 1 ≅ D).hom) ∧
      HEq f.toStrongTrans comparison ∧ quotientRoofCommutes J (tr.map l ≫ e.inv) (tr.map r) f := by
  intro Ab Q K K₀ tr
  unfold IsTwoTermDerivedPicardComparison at h
  dsimp only at h
  obtain ⟨W, l, r, e, hl, hlr, -, he, f, hf, hroof⟩ := h
  with_reducible exact ⟨W, l, r, e, f, hl, hlr, he, hf, hroof⟩

end HodgeAtoms.Stack
