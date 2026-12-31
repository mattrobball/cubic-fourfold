module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_standard_pair.pullback.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_standard_pair.rebracket.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.space_rep_equivalence

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "ProdSt(" A "," B ")" => StackOver.twoFibreProduct (toBaseHomL A) (toBaseHomL B)
local notation "pr₁(" A "," B ")" => (StackOver.twoFibreProductFst (toBaseHomL A) (toBaseHomL B)).left
local notation "pr₂(" A "," B ")" => (StackOver.twoFibreProductSnd (toBaseHomL A) (toBaseHomL B)).left

theorem exists_overProd_rebracket_coordinates {S : Scheme.{0}} (A P Q : Over S)
    (e : A ≅ Over.mk (pullback.fst P.hom Q.hom ≫ P.hom)) (X : StackOver S) :
    let U : StackOver S := ⟨schemeStack A.left, schemeStackMap A.hom⟩
    let V : StackOver S := ⟨schemeStack P.left, schemeStackMap P.hom⟩
    let W : StackOver S := ⟨schemeStack Q.left, schemeStackMap Q.hom⟩
    let Y := ProdSt(W,X)
    ∃ f : StackOver.Hom ProdSt(U,X) ProdSt(V,Y),
      f.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (f.left.vcomp (pr₂(V,Y).vcomp pr₂(W,X))) pr₂(U,X)) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (f.left.vcomp pr₁(V,Y))
        (pr₁(U,X).vcomp (schemeStackMap (e.hom.left ≫ pullback.fst P.hom Q.hom)))) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (f.left.vcomp (pr₂(V,Y).vcomp pr₁(W,X)))
        (pr₁(U,X).vcomp (schemeStackMap (e.hom.left ≫ pullback.snd P.hom Q.hom)))) := by
  intro U V W Y
  let B := Over.mk (pullback.fst P.hom Q.hom ≫ P.hom)
  let T : StackOver S := ⟨schemeStack B.left, schemeStackMap B.hom⟩
  let g : StackOver.Hom U T := Over.homMk (schemeStackMap e.hom.left) (by
    change (schemeStackMap e.hom.left).vcomp (schemeStackMap B.hom) = schemeStackMap A.hom
    rw [← schemeStackMap_comp_eq, Over.w e.hom])
  have hg : g.left.IsFiberwiseEquiv := by
    have : IsIso e.hom.left :=
      ⟨⟨e.inv.left, by rw [← Over.comp_left, e.hom_inv_id]; rfl,
        by rw [← Over.comp_left, e.inv_hom_id]; rfl⟩⟩
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro D
    exact schemeStackMap_isEquivalence e.hom.left ⟨op D⟩
  obtain ⟨k, hk, ⟨kp⟩, ⟨kq⟩⟩ := exists_schemeStackOverPullbackMap_both P Q
  let t : StackOver.Hom U ProdSt(V,W) := (show U.toOver ⟶ (ProdSt(V,W)).toOver from g ≫ k)
  obtain ⟨a, ha, ⟨ap⟩, ⟨ax⟩⟩ := exists_twoFibreProduct_replace_fst (Y := X) t (hg.comp hk)
  obtain ⟨b, hb, ⟨bx⟩, ⟨bp⟩, ⟨bq⟩⟩ := exists_twoFibreProduct_rebracket_both V W X
  let f : StackOver.Hom ProdSt(U,X) ProdSt(V,Y) :=
    (show (ProdSt(U,X)).toOver ⟶ (ProdSt(V,Y)).toOver from a ≫ b)
  let paste : ∀ {A B C D : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D) (b : B ⟶ D) (a : A ⟶ D),
      (v ≫ w ≅ b) → (u ≫ b ≅ a) → ((u ≫ v) ≫ w ≅ a) :=
    fun u v w b a h j => Bicategory.associator u v w ≪≫ Bicategory.whiskerLeftIso u h ≪≫ j
  let middle : ∀ {A B C D E : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D) (s : A ⟶ E) (t : E ⟶ C) (z : E ⟶ D),
      (u ≫ v ≅ s ≫ t) → (t ≫ w ≅ z) → (u ≫ (v ≫ w) ≅ s ≫ z) :=
    fun u v w s t z h j => (Bicategory.associator u v w).symm ≪≫
      Bicategory.whiskerRightIso h w ≪≫ Bicategory.associator s t w ≪≫ Bicategory.whiskerLeftIso s j
  refine ⟨f, ha.comp hb, ⟨paste a.left b.left _ _ _ bx ax⟩, ⟨?_⟩, ⟨?_⟩⟩
  · rw [schemeStackMap_comp_eq]
    exact paste a.left b.left _ _ _ bp (middle a.left _ pr₁(V,W) pr₁(U,X) t.left _ ap
      (paste g.left k.left _ _ _ kp (Iso.refl _)))
  · rw [schemeStackMap_comp_eq]
    exact paste a.left b.left _ _ _ bq (middle a.left _ pr₂(V,W) pr₁(U,X) t.left _ ap
      (paste g.left k.left _ _ _ kq (Iso.refl _)))

end HodgeAtoms.Stack
