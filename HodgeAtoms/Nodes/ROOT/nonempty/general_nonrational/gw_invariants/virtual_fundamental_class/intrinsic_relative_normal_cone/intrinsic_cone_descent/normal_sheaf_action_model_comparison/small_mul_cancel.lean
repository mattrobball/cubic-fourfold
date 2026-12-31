module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
public import Mathlib.AlgebraicGeometry.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_mul

public noncomputable section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

variable {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
open AlgebraicGeometry


/-- A faithful functor reflects a naturality square after comparison with two commuting rectangles. -/
theorem normalSmallMulCancel
    {U V : Type*} [Category* U] [Category* V] (n : U ⥤ V) [n.Faithful]
    {x y z w : U} (i : x ⟶ y) (j : z ⟶ w) (a : x ⟶ z) (b : y ⟶ w)
    {r s t u v l : V} (d : n.obj x ⟶ r) (e : n.obj y ⟶ s)
    (p : n.obj z ≅ t) (q : n.obj w ≅ u) (g : t ⟶ v) (h : u ⟶ l) (hh : IsIso h)
    (k : r ⟶ v) (m : s ⟶ l) (f : r ⟶ s) (f' : t ⟶ u) (f'' : v ⟶ l)
    (hi : n.map i ≫ e = d ≫ f)
    (hj : n.map j ≫ q.hom = p.hom ≫ f')
    (hf : f ≫ m = k ≫ f'')
    (hg : f' ≫ h = g ≫ f'')
    (ha : d ≫ k = n.map a ≫ p.hom ≫ g)
    (hb : e ≫ m = n.map b ≫ q.hom ≫ h) :
    i ≫ b = a ≫ j := by
  apply n.map_injective
  apply (cancel_mono (q.hom ≫ h)).mp
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, ← hb, ← Category.assoc,
    hi, Category.assoc, hf, ← Category.assoc, ha, Category.assoc, Category.assoc,
    Category.assoc, ← Category.assoc (n.map j), hj, Category.assoc, hg]

set_option quotPrecheck false in
local notation "S(" x ", " r ")" =>
  (⟨(x).base, (L.scalar (x).base r).obj (x).fiber⟩ : P.CoGrothendieck)


/-- Scaling the inner comparison square together with linear multiplication naturality gives the lifted multiplication square. -/
theorem normalSmallMulInner
    {U : Type*} [Category* U] (n : U ⥤ P.CoGrothendieck) [n.Faithful]
    {x y X Y : P.CoGrothendieck} (f : x ⟶ y) (k : X ⟶ Y)
    (s t : O.obj.obj (op y.base)) (s' t' : O.obj.obj (op x.base))
    (r : O.obj.obj (op Y.base)) (r' : O.obj.obj (op X.base))
    (hs : s' = O.obj.map f.base.op s) (ht : t' = O.obj.map f.base.op t)
    (hr : r' = O.obj.map k.base.op r) (hm : s' * t' = O.obj.map f.base.op (s * t))
    (cx : X ≅ S(x, t')) (cy : Y ≅ S(y, t))
    (hx : r' = O.obj.map cx.hom.base.op s') (hy : r = O.obj.map cy.hom.base.op s)
    {u v w l : U} (i : u ⟶ v) (j : w ⟶ l) (a : u ⟶ w) (b : v ⟶ l)
    (d : n.obj u ⟶ S(x, s' * t')) (e : n.obj v ⟶ S(y, s * t))
    (p : n.obj w ≅ S(X, r')) (q : n.obj l ≅ S(Y, r))
    (hk : k ≫ cy.hom = cx.hom ≫ normalPicardScaledArrowFrom L f t t' ht)
    (hi : n.map i ≫ e = d ≫ normalPicardScaledArrowFrom L f (s * t) (s' * t') hm)
    (hj : n.map j ≫ q.hom = p.hom ≫ normalPicardScaledArrowFrom L k r r' hr)
    (ha : d ≫ (ι P x.base).map ((L.scalarMul x.base s' t').hom.app x.fiber) =
      n.map a ≫ p.hom ≫ normalPicardScaledArrowFrom L cx.hom s' r' hx)
    (hb : e ≫ (ι P y.base).map ((L.scalarMul y.base s t).hom.app y.fiber) =
      n.map b ≫ q.hom ≫ normalPicardScaledArrowFrom L cy.hom s r hy) :
    i ≫ b = a ≫ j := by
  obtain ⟨_, hres, hmul⟩ := normalPicardScaledArrowFrom_mul L f s t s' t' hs ht
  have sq := normalPicardScaledArrowFrom_square L k cy.hom cx.hom
    (normalPicardScaledArrowFrom L f t t' ht) hk r' r s' s hr hy hx hres
  exact normalSmallMulCancel n i j a b d e p q _ _
    (normalPicardScaledArrowFrom_isIso L cy s r hy) _ _ _ _ _ hi hj hmul sq ha hb


end HodgeAtoms.Stack
