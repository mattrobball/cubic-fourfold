module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.tie_clause_cancel
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment.uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import Mathlib.CategoryTheory.Whiskering

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

universe vd

/-- With any fixed localized assignment, the truncation pushforward followed by
the representative comparison inverts the specified derived tie on total categories. -/
theorem linearEndpointCancellation {C : Type 1} [Category.{1} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type 1)]
    {X D : Type*} [Category* X] [Category.{vd} D] {Q : X ⥤ D}
    {H : X → PicardStackDiagram Cᵒᵖ} {h : ∀ K, (H K).Transition}
    {T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{1})}
    {G G' : PicardStackDiagram.LocalizedMaps H h Q.obj}
    {c c' : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)}
    (hG : IsDerivedPicardAssignment J T Q H h (@G) (@c))
    (hG' : IsDerivedPicardAssignment J T Q H h (@G') (@c'))
    (hρ : ∀ {K L : X} (f : Q.obj K ⟶ Q.obj L),
      ∃ (P : X) (α : P ⟶ K) (ψ : P ⟶ L), IsIso (Q.map α) ∧ Q.map α ≫ f = Q.map ψ)
    {K L : X} {A : D} {e : Q.obj L ≅ A}
    {γ : Type vd} {j₀ : γ} {μ : Type 1} {m : μ}
    {t : Arrow (Sheaf J AddCommGrpCat.{1})}
    {D' : PicardStackDiagram Cᵒᵖ} {hD' : D'.Transition}
    {η : D'.Hom (PicardStackDiagram.ofArrow J t) hD' (quotientPicardRestriction J t)}
    (he : PicardStackDiagram.IsEquivalence η)
    {w : (H L).diagram ⟶ abelianQuotientStack J t.left t.right t.hom}
    (ht : TieClause J T.obj (@G) K L e j₀ m η w) :
    ∃ (j : Q.obj K ≅ A) (sq : t ⟶ T.obj K)
      (g : (PicardStackDiagram.ofArrow J t).Hom (PicardStackDiagram.ofArrow J (T.obj K))
        (quotientPicardRestriction J _) (quotientPicardRestriction J _))
      (g' : (PicardStackDiagram.ofArrow J t).Hom (H K) (quotientPicardRestriction J _) (h K)),
      HEq j j₀ ∧ HEq sq m ∧ IsAdditiveQuotientPushforward J sq g ∧ HEq g' g ∧
      Nonempty (map g'.toStrongTrans ⋙ map (@G' K L (j.hom ≫ e.inv)).toStrongTrans ⋙ map w ≅
        𝟭 (PicardStackDiagram.ofArrow J t).diagram.CoGrothendieck) := by
  obtain ⟨j,d,sq,g,g',hj,hd,hs,hg,hg',⟨hi⟩⟩ :=
    TieClause.cancel J T.obj (@G) K L e j₀ m η w ht he (hG.1 K)
  obtain rfl := eq_of_heq hd
  obtain ⟨a,ha,_⟩ := IsDerivedPicardAssignment.maps_isIsomorphic J hG' hG hρ (j.hom ≫ e.inv)
  let i : (show (H K).diagram ⟶ (H L).diagram from (@G' K L (j.hom ≫ e.inv)).toStrongTrans) ≅
      (@G K L (j.hom ≫ e.inv)).toStrongTrans :=
    Pseudofunctor.StrongTrans.isoMk (fun z => @asIso _ _ _ _ (a.app z) (ha z))
      (fun φ => a.naturality φ)
  exact ⟨j, sq, g, g', hj, hs, hg, hg', ⟨Functor.isoWhiskerLeft (map g'.toStrongTrans)
    (Functor.isoWhiskerRight (coGrothendieckMapIso i) (map w)) ≪≫ hi⟩⟩

end HodgeAtoms.Stack
