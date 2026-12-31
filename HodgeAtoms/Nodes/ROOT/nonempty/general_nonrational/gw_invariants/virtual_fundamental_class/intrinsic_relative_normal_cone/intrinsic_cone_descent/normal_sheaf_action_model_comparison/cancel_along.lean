module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_fibrewise_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.tie_clause_cancel

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

/-- Cancel a tied comparison and transport its pushforward to a specified
equal target arrow, retaining the localized map up to heterogeneous equality. -/
theorem TieClause.cancelAlong {C0 : Type 1} [Category.{1} C0] (J : GrothendieckTopology C0)
    [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
    {X : Type*} {D : Type*} [Category.{1} D] {Q : X → D}
    {H : X → PicardStackDiagram C0ᵒᵖ} {h : ∀ K, (H K).Transition}
    (T : X → Arrow (Sheaf J AddCommGrpCat.{1}))
    (G : PicardStackDiagram.LocalizedMaps H h Q)
    (K L : X) {A' : D} (e : Q L ≅ A') (j1 : Q K ≅ A')
    {t b : Arrow (Sheaf J AddCommGrpCat.{1})} (m : t ⟶ b)
    {D' : PicardStackDiagram C0ᵒᵖ} {hD' : D'.Transition}
    (η : D'.Hom (PicardStackDiagram.ofArrow J t) hD' (quotientPicardRestriction J t))
    {P' : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat}
    (w : P' ⟶ abelianQuotientStack J t.left t.right t.hom)
    (ht : TieClause J T (@G) K L e j1 m η w)
    (he : PicardStackDiagram.IsEquivalence η)
    (hag : (⟨H K, h K⟩ : Σ P : PicardStackDiagram C0ᵒᵖ, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J (T K), quotientPicardRestriction J (T K)⟩)
    (hb : T K = b) :
    ∃ (g : (PicardStackDiagram.ofArrow J t).Hom (PicardStackDiagram.ofArrow J b)
        (quotientPicardRestriction J _) (quotientPicardRestriction J _))
      (d : (PicardStackDiagram.ofArrow J b).diagram ⟶ P'),
      IsAdditiveQuotientPushforward J m g ∧ HEq d (@G K L (j1.hom ≫ e.inv)).toStrongTrans ∧
      Nonempty (map g.toStrongTrans ⋙ map d ⋙ map w ≅ 𝟭 _) := by
  subst b
  obtain ⟨j,d,sq,g,g',hj,hd,hsq,hg,hg',hi⟩ :=
    TieClause.cancel J T (@G) K L e j1 m η w ht he hag
  obtain rfl := eq_of_heq hj
  obtain rfl := eq_of_heq hsq
  have aux (A : PicardStackDiagram C0ᵒᵖ) (a : A.Transition)
      (ha : (⟨A,a⟩ : Σ P : PicardStackDiagram C0ᵒᵖ, P.Transition) =
        ⟨PicardStackDiagram.ofArrow J (T K), quotientPicardRestriction J (T K)⟩)
      (u : (PicardStackDiagram.ofArrow J t).Hom A (quotientPicardRestriction J _) a)
      (v : A.diagram ⟶ P') (hu : HEq u g)
      (hv : Nonempty (map u.toStrongTrans ⋙ map v ⋙ map w ≅ 𝟭 _)) :
      ∃ v' : (PicardStackDiagram.ofArrow J (T K)).diagram ⟶ P',
        HEq v' v ∧ Nonempty (map g.toStrongTrans ⋙ map v' ⋙ map w ≅ 𝟭 _) := by
    obtain ⟨rfl,ha'⟩ := Sigma.mk.inj ha
    obtain rfl := eq_of_heq ha'
    obtain rfl := eq_of_heq hu
    exact ⟨v, HEq.rfl, hv⟩
  obtain ⟨v,hv,hvi⟩ := aux _ _ hag g' d hg' hi
  exact ⟨g,v,hg,hv.trans hd,hvi⟩

end HodgeAtoms.Stack
