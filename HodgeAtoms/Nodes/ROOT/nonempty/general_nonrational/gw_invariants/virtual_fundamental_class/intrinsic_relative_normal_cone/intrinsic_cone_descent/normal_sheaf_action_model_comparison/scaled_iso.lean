module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
public import Mathlib.AlgebraicGeometry.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api

public noncomputable section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

variable {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
open AlgebraicGeometry

/-- Compatible scaling preserves commutative squares in the total Picard category. -/
theorem normalPicardScaledArrowFrom_square
    {x y z w : P.CoGrothendieck} (a : x ⟶ y) (b : y ⟶ w) (c : x ⟶ z) (d : z ⟶ w)
    (e : a ≫ b = c ≫ d)
    (s : O.obj.obj (op x.base)) (t : O.obj.obj (op y.base))
    (u : O.obj.obj (op z.base)) (v : O.obj.obj (op w.base))
    (ha : s = O.obj.map a.base.op t) (hb : t = O.obj.map b.base.op v)
    (hc : s = O.obj.map c.base.op u) (hd : u = O.obj.map d.base.op v) :
    normalPicardScaledArrowFrom L a t s ha ≫ normalPicardScaledArrowFrom L b v t hb =
      normalPicardScaledArrowFrom L c u s hc ≫ normalPicardScaledArrowFrom L d v u hd := by
  have h : s = O.obj.map (a ≫ b).base.op v := by
    change s = O.obj.map (b.base.op ≫ a.base.op) v
    rw [Functor.map_comp, CommRingCat.comp_apply, ← hb, ← ha]
  refine (normalPicardScaledArrowFrom_comp L a b v t s hb ha h).symm.trans ?_
  suffices ∀ (k : x ⟶ w) (hk : s = O.obj.map k.base.op v), k = c ≫ d →
      normalPicardScaledArrowFrom L k v s hk =
        normalPicardScaledArrowFrom L c u s hc ≫ normalPicardScaledArrowFrom L d v u hd from this _ h e
  intro k hk he
  subst k
  exact normalPicardScaledArrowFrom_comp L c d v u s hd hc hk

/-- Scaling an isomorphism with compatible scalars gives an isomorphism. -/
theorem normalPicardScaledArrowFrom_isIso
    {x y : P.CoGrothendieck} (e : x ≅ y)
    (s : O.obj.obj (op y.base)) (t : O.obj.obj (op x.base))
    (h : t = O.obj.map e.hom.base.op s) :
    IsIso (normalPicardScaledArrowFrom L e.hom s t h) := by
  have back : s = O.obj.map e.inv.base.op t := by
    rw [h, ← CommRingCat.comp_apply, ← Functor.map_comp]
    change s = O.obj.map (e.inv ≫ e.hom).base.op s
    rw [Iso.inv_hom_id]
    change s = O.obj.map (𝟙 (op y.base)) s
    rw [CategoryTheory.Functor.map_id]
    rfl
  have aux {p q : P.CoGrothendieck} (a : p ⟶ q) (b : q ⟶ p) (he : a ≫ b = 𝟙 p)
      (u : O.obj.obj (op p.base)) (v : O.obj.obj (op q.base))
      (ha : u = O.obj.map a.base.op v) (hb : v = O.obj.map b.base.op u) :
      normalPicardScaledArrowFrom L a v u ha ≫ normalPicardScaledArrowFrom L b u v hb = 𝟙 _ := by
    have hi : u = O.obj.map (𝟙 p : p ⟶ p).base.op u := by
      change u = O.obj.map (𝟙 (op p.base)) u
      rw [CategoryTheory.Functor.map_id]
      rfl
    have hab : u = O.obj.map (a ≫ b).base.op u := by rw [he]; exact hi
    refine (normalPicardScaledArrowFrom_comp L a b u v u hb ha hab).symm.trans ?_
    exact (show ∀ (k : p ⟶ p) (hk : u = O.obj.map k.base.op u), k = 𝟙 p →
      normalPicardScaledArrowFrom L k u u hk = 𝟙 _ from
      fun k hk eq => by subst k; exact normalPicardScaledArrowFrom_id L _ _ hi) _ hab he
  exact ⟨normalPicardScaledArrowFrom L e.inv t s back,
    aux _ _ e.hom_inv_id t s h back, aux _ _ e.inv_hom_id s t back h⟩


end HodgeAtoms.Stack
