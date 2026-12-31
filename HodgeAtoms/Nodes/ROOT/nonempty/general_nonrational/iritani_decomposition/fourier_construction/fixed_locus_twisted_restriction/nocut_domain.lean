module

public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
public import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

/-- Realize a given natural isomorphism on total spaces by a cell. We retain its action
on families to check evaluation of the universal stable map. -/
theorem bigJFixed_nocut_domain {X : SchPseudofunctor.{0}} {n : ℕ} (a b : X ⟶ markedCurveStack.{0} n)
    (θ : ∀ z : CoGrothendieck X, (familyOf ((CoGrothendieck.map a).obj z).fiber).space.left.obj ≅
      (familyOf ((CoGrothendieck.map b).obj z).fiber).space.left.obj)
    (hb : ∀ z, (θ z).hom ≫ (familyOf ((CoGrothendieck.map b).obj z).fiber).space.hom.hom =
      (familyOf ((CoGrothendieck.map a).obj z).fiber).space.hom.hom)
    (hm : ∀ z j, ((familyOf ((CoGrothendieck.map a).obj z).fiber).marking j).hom ≫ (θ z).hom =
      ((familyOf ((CoGrothendieck.map b).obj z).fiber).marking j).hom)
    (hn : ∀ {z w : CoGrothendieck X} (f : z ⟶ w),
      markedCurveTotalMap ((CoGrothendieck.map a).map f) ≫ (θ w).hom =
        (θ z).hom ≫ markedCurveTotalMap ((CoGrothendieck.map b).map f)) :
    ∃ e : a ≅ b, ∀ (T : Scheme.{0}) (x : X.obj ⟨op T⟩),
      (familyHom (T := T) ((e.hom.as.app ⟨op T⟩).toNatTrans.app x)).left.hom =
        (θ ⟨T,x⟩).hom := by
  choose i hi ht using fun z => exists_iso_of_markedCurve_total_iso
    (x := (CoGrothendieck.map a).obj z) (y := (CoGrothendieck.map b).obj z) rfl (θ z)
    (by rw [hb]; exact ((congrArg (_ ≫ ·) (yoneda.map_id _)).trans (Category.comp_id _)).symm)
    (fun j => (hm z j).trans
      ((congrArg (· ≫ _) (yoneda.map_id _)).trans (Category.id_comp _)).symm)
  have hbase : ∀ z, (i z).hom.base = 𝟙 z.base := hi
  let η : CoGrothendieck.map a ≅ CoGrothendieck.map b := NatIso.ofComponents i
    (fun {z w} f => by
      apply markedCurveTotalMap_ext
      · change f.base ≫ (i w).hom.base = (i z).hom.base ≫ f.base
        rw [hbase, hbase]
        exact (Category.comp_id f.base).trans (Category.id_comp f.base).symm
      · rw [markedCurveTotalMap_comp, markedCurveTotalMap_comp, ht, ht]
        exact hn f)
  obtain ⟨e, he⟩ := exists_strongTransIso_of_total a b η hbase
  refine ⟨e, fun T x => ?_⟩
  rw [← markedCurveTotalMap_ι, he]
  exact ht ⟨T,x⟩

end HodgeAtoms.Stack
