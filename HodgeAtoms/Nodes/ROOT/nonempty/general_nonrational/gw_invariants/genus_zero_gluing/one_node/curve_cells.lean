module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso

/-! # Isomorphic families of marked curves give isomorphic maps to the stack of marked curves -/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

/-- An arrow of marked curves is determined by its map of bases and its map of total spaces. -/
theorem markedCurveArrow_ext {n : ℕ} {a b : CoGrothendieck (markedCurveStack.{0} n)} {f g : a ⟶ b}
    (hb : f.base = g.base) (ht : markedCurveTotalMap f = markedCurveTotalMap g) : f = g := by
  have h := markedCurveTotalMap_cartesian g
  exact (markedCurveTotalMap_existsUnique g.base (markedCurveTotalMap g) h.1 h.2).unique
    ⟨hb, ht⟩ ⟨rfl, rfl⟩

/-- Two maps from a stack to the stack of marked prestable curves are isomorphic if the curves they
give are isomorphic for every object, compatibly with the bases, the marks and all arrows. -/
theorem nonempty_iso_of_total {X : SchPseudofunctor.{0}} {n : ℕ} (a b : X ⟶ markedCurveStack.{0} n)
    (θ : ∀ z : CoGrothendieck X, (familyOf ((CoGrothendieck.map a).obj z).fiber).space.left.obj ≅
      (familyOf ((CoGrothendieck.map b).obj z).fiber).space.left.obj)
    (hb : ∀ z, (θ z).hom ≫ (familyOf ((CoGrothendieck.map b).obj z).fiber).space.hom.hom =
      (familyOf ((CoGrothendieck.map a).obj z).fiber).space.hom.hom)
    (hm : ∀ z j, ((familyOf ((CoGrothendieck.map a).obj z).fiber).marking j).hom ≫ (θ z).hom =
      ((familyOf ((CoGrothendieck.map b).obj z).fiber).marking j).hom)
    (hn : ∀ {z w : CoGrothendieck X} (f : z ⟶ w),
      markedCurveTotalMap ((CoGrothendieck.map a).map f) ≫ (θ w).hom =
        (θ z).hom ≫ markedCurveTotalMap ((CoGrothendieck.map b).map f)) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X) (G := markedCurveStack.{0} n))
      a b) := by
  have key : ∀ (x y : CoGrothendieck (markedCurveStack.{0} n)) (h : x.base = y.base)
      (t : (familyOf x.fiber).space.left.obj ≅ (familyOf y.fiber).space.left.obj),
      t.hom ≫ (familyOf y.fiber).space.hom.hom =
        (familyOf x.fiber).space.hom.hom ≫ yoneda.map (eqToHom h) →
      (∀ j, ((familyOf x.fiber).marking j).hom ≫ t.hom =
        yoneda.map (eqToHom h) ≫ ((familyOf y.fiber).marking j).hom) →
      ∃ f : x ⟶ y, f.base = eqToHom h ∧ markedCurveTotalMap f = t.hom := by
    intro x y h t h1 h2
    obtain ⟨f, hf, -⟩ := markedCurveTotalMap_existsUnique (eqToHom h) t.hom
      (IsPullback.of_horiz_isIso ⟨h1⟩) h2
    exact ⟨f, hf⟩
  choose F hF using fun z => key ((CoGrothendieck.map a).obj z) ((CoGrothendieck.map b).obj z) rfl (θ z)
    (by rw [hb]; exact ((congrArg (_ ≫ ·) (yoneda.map_id _)).trans (Category.comp_id _)).symm)
    (fun j => (hm z j).trans
      ((congrArg (· ≫ _) (yoneda.map_id _)).trans (Category.id_comp _)).symm)
  choose K hK using fun z => key ((CoGrothendieck.map b).obj z) ((CoGrothendieck.map a).obj z) rfl
    (θ z).symm
    (by
      rw [← hb z]
      exact ((θ z).inv_hom_id_assoc _).trans
        ((congrArg (_ ≫ ·) (yoneda.map_id _)).trans (Category.comp_id _)).symm)
    (fun j => by
      rw [← hm z j]
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (θ z).hom_inv_id).trans
        (Category.comp_id _))).trans
        ((congrArg (· ≫ _) (yoneda.map_id _)).trans (Category.id_comp _)).symm)
  have hFb : ∀ z, (F z).base = 𝟙 z.base := fun z => (hF z).1
  have hKb : ∀ z, (K z).base = 𝟙 z.base := fun z => (hK z).1
  let η : CoGrothendieck.map a ≅ CoGrothendieck.map b := NatIso.ofComponents
    (fun z =>
      { hom := F z
        inv := K z
        hom_inv_id := by
          refine markedCurveArrow_ext ?_ ?_
          · rw [CoGrothendieck.categoryStruct_comp_base, CoGrothendieck.categoryStruct_id_base,
              hFb, hKb]
            exact Category.comp_id _
          · rw [markedCurveTotalMap_comp, markedCurveTotalMap_id, (hF z).2, (hK z).2]
            exact (θ z).hom_inv_id
        inv_hom_id := by
          refine markedCurveArrow_ext ?_ ?_
          · rw [CoGrothendieck.categoryStruct_comp_base, CoGrothendieck.categoryStruct_id_base,
              hFb, hKb]
            exact Category.comp_id _
          · rw [markedCurveTotalMap_comp, markedCurveTotalMap_id, (hF z).2, (hK z).2]
            exact (θ z).inv_hom_id })
    (fun {z w} f => by
      refine markedCurveArrow_ext ?_ ?_
      · change ((CoGrothendieck.map a).map f ≫ F w).base = (F z ≫ (CoGrothendieck.map b).map f).base
        rw [CoGrothendieck.categoryStruct_comp_base, CoGrothendieck.categoryStruct_comp_base]
        change f.base ≫ (F w).base = (F z).base ≫ f.base
        rw [hFb, hFb]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      · change markedCurveTotalMap ((CoGrothendieck.map a).map f ≫ F w) =
          markedCurveTotalMap (F z ≫ (CoGrothendieck.map b).map f)
        rw [markedCurveTotalMap_comp, markedCurveTotalMap_comp]
        rw [(hF z).2, (hF w).2]
        exact hn f)
  exact strongTransIso_of_mapIso a b η fun z => hFb z

end HodgeAtoms
