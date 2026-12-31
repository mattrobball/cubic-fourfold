module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.slice_chain_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.picardStackMorphism_comp_left_inverse_isIsomorphic

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false

universe u v w

/-- If the chosen additive quotient pushforwards along two composable arrows `l` and `r` out
of the same arrow are both equivalences of Picard stack diagrams, then there is an additive
equivalence between the quotient stack of the target of `l` and that of the target of `r`
such that the pushforward along `l` followed by it is isomorphic to the pushforward along
`r`. -/
theorem exists_roof_pushforward_comparison
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {W D E : Arrow (Sheaf J AddCommGrpCat.{w})} (l : W ⟶ D) (r : W ⟶ E)
    (hEqL : PicardStackDiagram.IsEquivalence (additiveQuotientPushforward J l))
    (hEqR : PicardStackDiagram.IsEquivalence (additiveQuotientPushforward J r)) :
    ∃ f : (PicardStackDiagram.ofArrow J D).Hom (PicardStackDiagram.ofArrow J E)
        (quotientPicardRestriction J D) (quotientPicardRestriction J E),
      PicardStackDiagram.IsEquivalence f ∧
      ((additiveQuotientPushforward J l).comp f).IsIsomorphic
        (additiveQuotientPushforward J r) := by
  set Lf := additiveQuotientPushforward J l with hLf
  clear_value Lf
  set Rt := additiveQuotientPushforward J r with hRt
  clear_value Rt
  obtain ⟨G, hG1, hG2⟩ := hEqL
  have hEqG : PicardStackDiagram.IsEquivalence G := ⟨_, hG2, hG1⟩
  have hEqRt : PicardStackDiagram.IsEquivalence Rt := hEqR
  let f := G.comp Rt
  have hEqF := picardStackDiagram_comp_isEquivalence hEqG hEqRt
  have hIsoLff : (Lf.comp f).IsIsomorphic Rt :=
    picardStackMorphism_comp_left_inverse_isIsomorphic Lf G Rt hG1
  refine ⟨f, hEqF, ?_⟩
  exact hIsoLff

/-- Casting an equivalence along an equality of codomains gives a 1-morphism heterogeneously
equal to any 1-morphism equal to its forward part. -/
theorem heq_hom_cast_equivalence
    {B : Type u} [Bicategory.{w, v} B] {S Q Q' : B}
    (h : Q = Q') (e : Bicategory.Equivalence S Q) {η : S ⟶ Q}
    (he : e.hom = η) :
    HEq η (h ▸ e).hom := by
  cases h
  cases he
  exact HEq.rfl

end HodgeAtoms.Stack
