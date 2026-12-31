module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

/-! # Points of the universal curve after a change of base

A point of the universal curve over a family is a section of the curve of the family. The section is
the same when the family and the universal curve are replaced by their pullbacks along a change of
the stack of prestable curves. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- An isomorphism of two objects of a category, moved along a change of base of the category. -/
private theorem cell_inv_comp {X₁ X₂ V : Type*} [Category* X₁] [Category* X₂] [Category* V]
    (b₁ : X₁ ⥤ V) (b₂ : X₂ ⥤ V) (i : X₂ ⥤ X₁) (u : i ⋙ b₁ ⟶ b₂) (u' : b₂ ⟶ i ⋙ b₁)
    (hu : ∀ q, u.app q ≫ u'.app q = 𝟙 _) {m k : X₁} {p q : X₂} (φ : q ⟶ p) (z : i.obj p ⟶ m)
    (d : k ⟶ i.obj q) {j : k ⟶ m} (hj : j = d ≫ i.map φ ≫ z) {g₁ g₂ : V}
    (e₁ : b₁.obj k ⟶ g₁) (e₁' : g₁ ⟶ b₁.obj k) (h₁ : e₁' ≫ e₁ = 𝟙 _)
    (e₂ : b₂.obj q ⟶ g₂) (e₂' : g₂ ⟶ b₂.obj q) (h₂ : e₂ ≫ e₂' = 𝟙 _) (a : g₁ ⟶ g₂)
    (h : (b₁.map d ≫ u.app q) ≫ e₂ = e₁ ≫ a) :
    e₁' ≫ b₁.map j = (a ≫ e₂' ≫ b₂.map φ) ≫ u'.app p ≫ b₁.map z := by
  have h3 : e₁' ≫ b₁.map d = a ≫ e₂' ≫ u'.app q := by
    have h4 : b₁.map d = e₁ ≫ a ≫ e₂' ≫ u'.app q := by
      rw [← Category.assoc e₁ a, ← h]
      simp only [Category.assoc]
      rw [reassoc_of% h₂, hu]
      exact (Category.comp_id _).symm
    rw [h4, reassoc_of% h₁]
  have hn : b₂.map φ ≫ u'.app p = u'.app q ≫ b₁.map (i.map φ) := u'.naturality φ
  rw [hj, Functor.map_comp, Functor.map_comp, reassoc_of% h3]
  simp only [Category.assoc]
  rw [reassoc_of% hn]

/-- Let `b₁`, `c₁` send a stack `B₁` and its universal curve `C₁` to families of curves and their
universal curve, and let `B₂`, `C₂` be a change of base of them. Let `x` be a family with a
comparison `z` of its images in the two base stacks, and let `c` be a point of the universal curve
over it. The section of the curve defined by `c` over `B₂`, carried along `z`, is the section
defined by the image of `c` over `B₁`. -/
theorem curveSection_baseChange {n : ℕ} {B₁ B₂ C₁ C₂ M : SchPseudofunctor.{0}}
    (q₁ : C₁ ⟶ B₁) (b₁ : B₁ ⟶ markedCurveStack.{0} n)
    (c₁ : C₁ ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e₁ : q₁ ≫ b₁ ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
    (q₂ : C₂ ⟶ B₂) (b₂ : B₂ ⟶ markedCurveStack.{0} n)
    (c₂ : C₂ ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e₂ : q₂ ≫ b₂ ≅ c₂ ≫ (universalPrestableCurve.{0} n).data.projection)
    (i : B₂ ⟶ B₁) (k : C₂ ⟶ C₁) (d : k ≫ q₁ ≅ q₂ ≫ i) (ib : i ≫ b₁ ≅ b₂) (kc : k ≫ c₁ ≅ c₂)
    (hd : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : C₂.obj T),
      (fib[b₁,T].map ((d.hom.as.app T).toNatTrans.app x) ≫
          (ib.hom.as.app T).toNatTrans.app (fib[q₂,T].obj x)) ≫ (e₂.hom.as.app T).toNatTrans.app x =
        (e₁.hom.as.app T).toNatTrans.app (fib[k,T].obj x) ≫
          fib[(universalPrestableCurve.{0} n).data.projection,T].map
            ((kc.hom.as.app T).toNatTrans.app x))
    (p₁ : M ⟶ B₁) (p₂ : M ⟶ B₂) (z : p₁ ≅ p₂ ≫ i) (T : Scheme.{0}) (x : M.obj ⟨op T⟩)
    (c : C₂.obj ⟨op T⟩) (φ : fib[p₂,⟨op T⟩].obj x ≅ fib[q₂,⟨op T⟩].obj c)
    (j : fib[p₁,⟨op T⟩].obj x ≅ fib[q₁,⟨op T⟩].obj (fib[k,⟨op T⟩].obj c))
    (hj : j.inv = (d.hom.as.app ⟨op T⟩).toNatTrans.app c ≫ fib[i,⟨op T⟩].map φ.inv ≫
      (z.inv.as.app ⟨op T⟩).toNatTrans.app x) :
    (fib[c₁,⟨op T⟩].obj (fib[k,⟨op T⟩].obj c)).val.section_.hom ≫
        (MarkedCurveSections.familyHom (T := T)
          ((e₁.inv.as.app ⟨op T⟩).toNatTrans.app (fib[k,⟨op T⟩].obj c) ≫
            fib[b₁,⟨op T⟩].map j.inv)).left.hom =
      ((fib[c₂,⟨op T⟩].obj c).val.section_.hom ≫
        (MarkedCurveSections.familyHom (T := T) ((e₂.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
          fib[b₂,⟨op T⟩].map φ.inv)).left.hom) ≫
        (MarkedCurveSections.familyHom (T := T)
          ((ib.inv.as.app ⟨op T⟩).toNatTrans.app (fib[p₂,⟨op T⟩].obj x) ≫
            fib[b₁,⟨op T⟩].map ((z.inv.as.app ⟨op T⟩).toNatTrans.app x))).left.hom := by
  have hu (q) : (ib.hom.as.app ⟨op T⟩).toNatTrans.app q ≫
      (ib.inv.as.app ⟨op T⟩).toNatTrans.app q = 𝟙 _ :=
    congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app q) ib.hom_inv_id
  have h₁ : (e₁.inv.as.app ⟨op T⟩).toNatTrans.app (fib[k,⟨op T⟩].obj c) ≫
      (e₁.hom.as.app ⟨op T⟩).toNatTrans.app (fib[k,⟨op T⟩].obj c) = 𝟙 _ :=
    congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app (fib[k,⟨op T⟩].obj c)) e₁.inv_hom_id
  have h₂ : (e₂.hom.as.app ⟨op T⟩).toNatTrans.app c ≫
      (e₂.inv.as.app ⟨op T⟩).toNatTrans.app c = 𝟙 _ :=
    congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app c) e₂.hom_inv_id
  have h := cell_inv_comp fib[b₁,⟨op T⟩] fib[b₂,⟨op T⟩] fib[i,⟨op T⟩]
    (ib.hom.as.app ⟨op T⟩).toNatTrans (ib.inv.as.app ⟨op T⟩).toNatTrans hu φ.inv
    ((z.inv.as.app ⟨op T⟩).toNatTrans.app x) ((d.hom.as.app ⟨op T⟩).toNatTrans.app c) hj
    _ _ h₁ _ _ h₂ (fib[(universalPrestableCurve.{0} n).data.projection,⟨op T⟩].map
      ((kc.hom.as.app ⟨op T⟩).toNatTrans.app c)) (hd ⟨op T⟩ c)
  have hs : (fib[c₁,⟨op T⟩].obj (fib[k,⟨op T⟩].obj c)).val.section_.hom ≫
      (MarkedCurveSections.familyHom (T := T)
        (fib[(universalPrestableCurve.{0} n).data.projection,⟨op T⟩].map
          ((kc.hom.as.app ⟨op T⟩).toNatTrans.app c))).left.hom =
      (fib[c₂,⟨op T⟩].obj c).val.section_.hom :=
    congrArg (fun s => s.section_.hom) ((kc.hom.as.app ⟨op T⟩).toNatTrans.app c).map_val
  refine (congrArg (fun r => _ ≫ (MarkedCurveSections.familyHom (T := T) r).left.hom) h).trans ?_
  refine (congrArg (_ ≫ ·) ((familyHom_comp_left_hom (T := T) _ _).trans
    (congrArg (· ≫ _) (familyHom_comp_left_hom (T := T) _ _)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hs)

end HodgeAtoms
