module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence
import Mathlib.CategoryTheory.Whiskering

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

private theorem cancel_total_comparison {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    (η : A ⥤ B) [η.IsEquivalence] (c : A ⥤ C) (g : B ⥤ C) (d : C ⥤ D) (w : D ⥤ B)
    (hc : c ≅ η ⋙ g) (ht : (c ⋙ d) ⋙ w ≅ η) :
    Nonempty (g ⋙ d ⋙ w ≅ 𝟭 B) := by
  let i : η ⋙ g ⋙ d ⋙ w ≅ η :=
    Functor.isoWhiskerRight hc.symm (d ⋙ w) ≪≫ ht
  let e := η.asEquivalence
  exact ⟨(Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight e.counitIso.symm (g ⋙ d ⋙ w) ≪≫
    Functor.isoWhiskerLeft e.inverse i ≪≫ e.counitIso⟩

private theorem cancel_picard_comparison {C : Type*} [Category* C]
    {P Q R R' : PicardStackDiagram Cᵒᵖ}
    {p : P.Transition} {q : Q.Transition} {r : R.Transition} {r' : R'.Transition}
    (hr : (⟨R, r⟩ : Σ D : PicardStackDiagram Cᵒᵖ, D.Transition) = ⟨R', r'⟩)
    (η : P.Hom Q p q) (he : PicardStackDiagram.IsEquivalence η)
    (c a : P.Hom R p r) (g : Q.Hom R' q r')
    (ha : HEq a (η.comp g)) (hc : c.IsIsomorphic a)
    {S : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (d : R.diagram ⟶ S) (w : S ⟶ Q.diagram)
    (ht : Nonempty (map (c.toStrongTrans ≫ d) ⋙ map w ≅ map η.toStrongTrans)) :
    ∃ g' : Q.Hom R q r, HEq g' g ∧
      Nonempty (map g'.toStrongTrans ⋙ map d ⋙ map w ≅ 𝟭 Q.diagram.CoGrothendieck) := by
  cases hr
  obtain rfl := eq_of_heq ha
  obtain ⟨m, hi, _⟩ := hc
  let i : (show P.diagram ⟶ R.diagram from c.toStrongTrans) ≅
      η.toStrongTrans ≫ g.toStrongTrans :=
    Pseudofunctor.StrongTrans.isoMk (fun x => @asIso _ _ _ _ (m.app x) (hi x))
      (fun φ => m.naturality φ)
  have h := coGrothendieckMapIso i
  rw [Pseudofunctor.CoGrothendieck.map_comp_eq] at h ht
  have := coGrothendieckMap_isEquivalence η.toStrongTrans he.app_isEquivalence
  exact ⟨g, HEq.rfl, cancel_total_comparison _ _ _ _ _ h ht.some⟩

universe vd in
/-- Remove the scalar extension comparison from the total functor equation.
Only the pushforward of the truncation square, the derived comparison and the
chosen linear presentation remain. -/
theorem TieClause.cancel {C0 : Type 1} [Category.{1} C0] (J : GrothendieckTopology C0)
    [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
    {X : Type*} {D : Type*} [Category.{vd} D] {Q : X → D}
    {H : X → PicardStackDiagram C0ᵒᵖ} {h : ∀ K, (H K).Transition}
    (T : X → Arrow (Sheaf J AddCommGrpCat.{1}))
    (G : PicardStackDiagram.LocalizedMaps H h Q)
    (K L : X) {A' : D} (e : Q L ≅ A')
    {γ : Type vd} (j1 : γ) {μ : Type 1} (m : μ)
    {t : Arrow (Sheaf J AddCommGrpCat.{1})}
    {D' : PicardStackDiagram C0ᵒᵖ} {hD' : D'.Transition}
    (η : D'.Hom (PicardStackDiagram.ofArrow J t) hD' (quotientPicardRestriction J t))
    {P' : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat}
    (w : P' ⟶ abelianQuotientStack J t.left t.right t.hom)
    (ht : TieClause J T (@G) K L e j1 m η w)
    (he : PicardStackDiagram.IsEquivalence η)
    (hag : (⟨H K, h K⟩ : Σ P : PicardStackDiagram C0ᵒᵖ, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J (T K), quotientPicardRestriction J (T K)⟩) :
    ∃ (j : Q K ≅ A') (d : (H K).diagram ⟶ P') (sq : t ⟶ T K)
      (g : (PicardStackDiagram.ofArrow J t).Hom (PicardStackDiagram.ofArrow J (T K))
        (quotientPicardRestriction J _) (quotientPicardRestriction J _))
      (g' : (PicardStackDiagram.ofArrow J t).Hom (H K) (quotientPicardRestriction J _) (h K)),
      HEq j j1 ∧ HEq d (@G K L (j.hom ≫ e.inv)).toStrongTrans ∧ HEq sq m ∧
      IsAdditiveQuotientPushforward J sq g ∧ HEq g' g ∧
      Nonempty (map g'.toStrongTrans ⋙ map d ⋙ map w ≅
        𝟭 (PicardStackDiagram.ofArrow J t).diagram.CoGrothendieck) := by
  obtain ⟨j, c, d, _, hd, hj, hi, sq, g, a, hs, hg, ha, hc⟩ :=
    TieClause_witnesses J T (@G) K L e j1 m η w ht
  obtain ⟨g', hg', h⟩ := cancel_picard_comparison hag η he c a g ha hc d w hi
  exact ⟨j, d, sq, g, g', hj, hd, hs, hg, hg', h⟩

end HodgeAtoms.Stack
