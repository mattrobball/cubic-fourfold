module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_mul
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

universe vc uc w

/-- A faithful functor detects a multiplication pasting after transport of the
product and iterated endpoints. -/
theorem normalMulDiagram {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [F.Faithful] {p t u v x y : A} {a b c : B}
    (f : p ⟶ t) (g : t ⟶ u) (h : u ⟶ y)
    (i : p ⟶ v) (j : v ⟶ x) (k : x ⟶ y)
    {l : F.obj t ⟶ c} {r : F.obj p ⟶ a} {w : b ⟶ c}
    (e : a = b) (ex : F.obj x = b) (ey : F.obj y = c)
    (hl : HEq (F.map g ≫ F.map h) l) (hr : HEq (F.map i ≫ F.map j) r)
    (hw : HEq (F.map k) w) (he : r ≫ eqToHom e ≫ w = F.map f ≫ l) :
    f ≫ g ≫ h = i ≫ j ≫ k := by
  subst a b c
  apply F.map_injective
  simp only [Functor.map_comp]
  rw [← Category.assoc (F.map i), eq_of_heq hr, eq_of_heq hw, eq_of_heq hl]
  simpa using he.symm

open Pseudofunctor.CoGrothendieck (map)
set_option backward.isDefEq.respectTransparency false in
/-- The product and iteration points and the multiplication cell in coordinates. -/
theorem normalMulCoordinates {C : Type uc} [Category.{vc} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (inner : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)).CoGrothendieck)
    (r : R.obj (op inner.base)) (n : ScalarMultiplicationAt L inner r) :
    let Q := map (TauCeti.Stack.twoFiberProduct.snd.{w+1,w,vc,uc} (scalarProdSnd R X) (totalStackProj P))
    let A := map (nativeScalarAction L)
    let T := totalStackComparison P
    ∀ (x : P.CoGrothendieck) (s t : R.obj (op x.base.base)),
      T.obj (Q.obj inner) = x → HEq r s → HEq inner.fiber.fst.1.as t →
      HEq n.product.fiber.fst.1.as (s * t) ∧ HEq n.iterated.fiber.fst.1.as s ∧
      T.obj (A.obj n.product) = ⟨x.base, (L.scalar x.base (s * t)).obj x.fiber⟩ ∧
      T.obj (A.obj n.iterated) = ⟨x.base, (L.scalar x.base s).obj ((L.scalar x.base t).obj x.fiber)⟩ ∧
      HEq (T.map n.cell) ((ι P x.base).map ((L.scalarMul x.base s t).hom.app x.fiber)) := by
  intro Q A T x s t hx hs ht
  subst x
  cases eq_of_heq hs
  cases eq_of_heq ht
  refine ⟨?_, ?_, ?_, ?_, normalNativeMulMap L inner r n⟩
  · rw [n.product_eq]; rfl
  · rw [n.iterated_eq]; rfl
  · rw [n.product_eq]; rfl
  · rw [n.iterated_eq]; rfl

end HodgeAtoms.Stack
