module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_corner
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.classification
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.comparison
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.torsor_square
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.unit_arrow
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.value
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.unit_section
import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison stackActionQuotientForget
/-- The classified unit of the quotient atlas maps to the tautological point of the good pair. -/
theorem mixedMarkedTorsorParameter {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    let F := quotientSlice G.X (Over.mk (𝟙 S))
    let J := sliceExtensionTotalComparison F
    let L := trivialTorsorFunctor G
    let T := schemeStackTotalFunctor S
    ∀ (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ J ≅ T ⋙ L) (B : Over S)
      (y : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
      (ε : L.obj y.E ⟶ (⟨B,y⟩ : F.CoGrothendieck))
      (hf : ∀ V, IsGroupoid (F.obj ⟨V⟩)) (hs : F.IsStack (Scheme.fppfTopology.over S))
      (c : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension F)
      (H : MarkedSectionSquare F hf hs L n E y.E B y.π y ε c),
    let π := schemeStackMap y.π.left
    let t := schemeStackMap y.E.hom
    ∀ {P Z Q X : SchPseudofunctor.{u}}
      (v : P ⟶ Z) (w : P ⟶ (schemeStack y.E.left).toSchPseudofunctor)
      (z : Z ⟶ (schemeStack B.left).toSchPseudofunctor)
      (f : Z ⟶ Q) (q : Q ⟶ sliceExtension F) (i : X ⟶ Q)
      (l : X ⟶ (schemeStack S).toSchPseudofunctor) (p : P ⟶ X)
      (β : i ≫ q ≅ l ≫ n) (δ : v ≫ z ≅ w ≫ π) (α : f ≫ q ≅ z ≫ c)
      (γ : v ≫ f ≅ p ≫ i) (e : p ≫ l ≅ w ≫ t)
      (_ : ∀ V x, (q.app V).toFunctor.map (cellAt γ.hom V x) ≫
        cellAt β.hom V ((p.app V).toFunctor.obj x) ≫
        (n.app V).toFunctor.map (cellAt e.hom V x) ≫
        cellAt H.cell.hom V ((w.app V).toFunctor.obj x) ≫
        (c.app V).toFunctor.map (cellAt δ.inv V x) =
        cellAt α.hom V ((v.app V).toFunctor.obj x))
      (W : Q.CoGrothendieck ⥤ F.CoGrothendieck) (eQ : map q ⋙ J ≅ W)
      (ρ : map f ⋙ W ⟶ (Functor.const _).obj (⟨B,y⟩ : F.CoGrothendieck))
      (_ : ∀ x, ρ.app x = eQ.inv.app ((map f).obj x) ≫ J.map (coGrothendieckCellComponent α x) ≫
        H.cone.app ((map z).obj x)) (x : P.CoGrothendieck) (V : Over S)
      (h : V = T.obj ((map l).obj ((map p).obj x)))
      (a : W.obj ((map i).obj ((map p).obj x)) ≅ L.obj V)
      (_ : eQ.inv.app ((map i).obj ((map p).obj x)) ≫
        J.map (coGrothendieckCellComponent β ((map p).obj x)) ≫
        E.hom.app ((map l).obj ((map p).obj x)) = a.hom ≫ L.map (eqToHom h))
      (κ : W.obj ((map i).obj ((map p).obj x)) ⟶ W.obj ((map f).obj ((map v).obj x)))
      (_ : κ ≫ W.map (coGrothendieckCellComponent γ x) = 𝟙 _),
      ∃ g : V ⟶ y.E, (∃ h, g.left = eqToHom h ≫ ((map w).obj x).fiber.down.as) ∧
        (a.inv ≫ κ) ≫ ρ.app ((map v).obj x) = L.map g ≫ ε := by
  intro F J L T n E B y ε hf hs c H π t P Z Q X v w z f q i l p β δ α γ e
    hcell W eQ ρ hρ x V h a ha κ hκ
  obtain ⟨g₂, hg₂, ht⟩ := H.test ((map w).obj x)
  let g₁ := T.map (coGrothendieckCellComponent e x)
  refine ⟨eqToHom h ≫ g₁ ≫ g₂, ?_, ?_⟩
  · obtain ⟨h₁, hh₁⟩ := schemeStackTotalFunctor_map_left
      (coGrothendieckCellComponent e x) ⟨rfl, coGrothendieckCellComponent_base e x⟩
    obtain ⟨h₂, hh₂⟩ := hg₂
    refine ⟨(congrArg Over.left h).trans (h₁.trans h₂), ?_⟩
    change g₁.left = eqToHom h₁ at hh₁
    simp only [Over.comp_left, hh₁, hh₂, eqToHom_trans_assoc]
    rw [show (eqToHom h).left = eqToHom (congrArg Over.left h) from eqToHom_map (Over.forget S) h,
      eqToHom_trans_assoc]
  · have hm := (congrArg (a.inv ≫ ·) ha).trans (a.inv_hom_id_assoc _)
    refine (unitArrow_comp_classification H.cell β δ α γ e hcell J H.cone (T ⋙ L) E
      W eQ ρ hρ x a.inv κ hκ (L.map (eqToHom h)) hm (L.map g₂) ε (by rw [coGrothendieckCellComponent_eq]; exact ht)).trans ?_
    exact congrArg (· ≫ ε) (((L.map_comp (eqToHom h) _).trans (congrArg (L.map (eqToHom h) ≫ ·)
      (L.map_comp g₁ g₂))).symm)
end HodgeAtoms.Stack
