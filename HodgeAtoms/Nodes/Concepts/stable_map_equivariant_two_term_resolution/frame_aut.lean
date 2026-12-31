module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import StacksFrontier.CategoryTheory.Monoidal.GroupObjectFromHoms

public noncomputable section
open CategoryTheory
open scoped MonObj

namespace HodgeAtoms

universe u v

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    (D : C → Type u) [∀ T, Category.{v} (D T)] (X : ∀ T, D T)
    (F : ∀ {T T' : C}, (T' ⟶ T) → D T ⥤ D T')
    (l : ∀ {T T' : C} (f : T' ⟶ T), X T' ≅ (F f).obj (X T))

/-- If maps into an object naturally represent fibre automorphisms with restrictions by conjugation, there is a group structure with multiplication given by composition in diagram order. -/
theorem frameGroupOfPointEquiv (G : C) (a : ∀ T, (T ⟶ G) ≃ (X T ≅ X T))
    (hn : ∀ {T T' : C} (f : T' ⟶ T) (g : T ⟶ G),
      a T' (f ≫ g) = l f ≪≫ (F f).mapIso (a T g) ≪≫ (l f).symm) :
    ∃ _inst : GrpObj G, (∀ T, a T 1 = Iso.refl _) ∧
      ∀ T x y, a T (x * y) = a T x ≪≫ a T y := by
  let e T := (a T).symm (Iso.refl _)
  let m T x y := (a T).symm (a T x ≪≫ a T y)
  let i T x := (a T).symm (a T x).symm
  have he T : a T (e T) = Iso.refl _ := (a T).apply_symm_apply _
  have hm T x y : a T (m T x y) = a T x ≪≫ a T y := (a T).apply_symm_apply _
  have hi T x : a T (i T x) = (a T x).symm := (a T).apply_symm_apply _
  have ec {T T' : C} (f : T' ⟶ T) : f ≫ e T = e T' := by
    apply (a T').injective
    rw [hn, he, he]
    simp
  have mc {T T' : C} (f : T' ⟶ T) (x y : T ⟶ G) :
      f ≫ m T x y = m T' (f ≫ x) (f ≫ y) := by
    apply (a T').injective
    rw [hn, hm, hm, hn, hn]
    ext
    simp
  have em (T : C) x : m T (e T) x = x := by apply (a T).injective; rw [hm, he, Iso.refl_trans]
  have me (T : C) x : m T x (e T) = x := by apply (a T).injective; rw [hm, he, Iso.trans_refl]
  have ma (T : C) x y z : m T (m T x y) z = m T x (m T y z) := by
    apply (a T).injective
    simp only [hm, Iso.trans_assoc]
  have im (T : C) x : m T (i T x) x = e T := by apply (a T).injective; rw [hm, hi, he]; simp
  have mi (T : C) x : m T x (i T x) = e T := by apply (a T).injective; rw [hm, hi, he]; simp
  refine ⟨Stacks.CategoryTheory.grpObjOfHoms G e m i ec mc em me ma im mi, ?_, ?_⟩
  · exact fun T => (congrArg (a T) (Stacks.CategoryTheory.grpObjOfHoms_hom_one
      G e m i ec mc em me ma im mi T)).trans (he T)
  · exact fun T x y => (congrArg (a T) (Stacks.CategoryTheory.grpObjOfHoms_hom_mul
      G e m i ec mc em me ma im mi T x y)).trans (hm T x y)

set_option backward.isDefEq.respectTransparency false in
/-- For a family of represented isomorphism fibres whose restrictions use a common source comparison, precomposition represents a left action of the represented automorphism group. -/
theorem frameActionOfPointEquiv {G U W : C} [GrpObj G] (π : W ⟶ U)
    (a : ∀ T, (T ⟶ G) ≃ (X T ≅ X T))
    (hn : ∀ {T T' : C} (f : T' ⟶ T) (g : T ⟶ G),
      a T' (f ≫ g) = l f ≪≫ (F f).mapIso (a T g) ≪≫ (l f).symm)
    (ho : ∀ T, a T 1 = Iso.refl _) (hm : ∀ T x y, a T (x * y) = a T x ≪≫ a T y)
    (Y : ∀ T, (T ⟶ U) → D T)
    (r : ∀ {T T' : C} (f : T' ⟶ T) (p : T ⟶ U), Y T' (f ≫ p) ≅ (F f).obj (Y T p))
    (b : ∀ T (p : T ⟶ U), {x : T ⟶ W // x ≫ π = p} ≃ (X T ≅ Y T p))
    (hb : ∀ {T T' : C} (f : T' ⟶ T) (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}),
      b T' (f ≫ p) ⟨f ≫ x.val, by rw [Category.assoc, x.property]⟩ =
        l f ≪≫ (F f).mapIso (b T p x) ≪≫ (r f p).symm) :
    ∃ _inst : ModObj G W, ∀ T (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}) (g : T ⟶ G),
      g • x.val = ((b T p).symm (a T g ≪≫ b T p x)).val := by
  let m (T : C) (g : T ⟶ G) (x : T ⟶ W) :=
    ((b T (x ≫ π)).symm (a T g ≪≫ b T (x ≫ π) ⟨x,rfl⟩)).val
  have eq (T : C) (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}) (g : T ⟶ G) :
      m T g x.val = ((b T p).symm (a T g ≪≫ b T p x)).val := by
    rcases x with ⟨x,rfl⟩
    rfl
  have mc {T T' : C} (f : T' ⟶ T) (g : T ⟶ G) (x : T ⟶ W) :
      f ≫ m T g x = m T' (f ≫ g) (f ≫ x) := by
    let p := x ≫ π
    let y := (b T p).symm (a T g ≪≫ b T p ⟨x,rfl⟩)
    let z : {w : T' ⟶ W // w ≫ π = f ≫ p} := ⟨f ≫ y.val, by rw [Category.assoc, y.property]⟩
    rw [eq T' (f ≫ p) ⟨f ≫ x, Category.assoc _ _ _⟩ (f ≫ g)]
    refine congrArg Subtype.val (show z = (b T' (f ≫ p)).symm _ from ?_)
    apply (b T' (f ≫ p)).injective
    rw [Equiv.apply_symm_apply, hn, hb f p ⟨x,rfl⟩, show b T' (f ≫ p) z = _ from hb f p y]
    ext
    simp [y]
  have mo (T : C) (x : T ⟶ W) : m T 1 x = x := by simp [m,ho]
  have mm (T : C) (g h : T ⟶ G) (x : T ⟶ W) :
      m T (g * h) x = m T g (m T h x) := by
    let y := (b T (x ≫ π)).symm (a T h ≪≫ b T (x ≫ π) ⟨x,rfl⟩)
    change _ = m T g y.val
    rw [eq T _ y g]
    simp only [m,y,hm,Iso.trans_assoc,Equiv.apply_symm_apply]
  refine ⟨Stacks.CategoryTheory.modObjOfHoms W m mc mo mm, ?_⟩
  exact fun T p x g => (Stacks.CategoryTheory.modObjOfHoms_hom_smul W m mc mo mm T g x.val).trans
    (eq T p x g)

end HodgeAtoms
