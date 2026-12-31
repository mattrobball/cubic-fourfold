module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Basic

public import Mathlib.CategoryTheory.Functor.FullyFaithful

public section
open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- An identification at one common test transports along all isomorphisms of tests. -/
theorem markedChartOrbit {C X Y : Type*} [Category* C] [Category* X] [Category* Y]
    (P : C ⥤ X) [P.Full] [P.Faithful] (Q : C ⥤ Y)
    {F : Xᵒᵖ ⥤ AddCommGrpCat.{1}} {G : Yᵒᵖ ⥤ AddCommGrpCat.{1}}
    (a : P.op ⋙ F ⟶ Q.op ⋙ G) {U : X} {V : Y}
    (u : F.obj (op U)) (v : G.obj (op V))
    (h : ∃ (x : C) (r : U ≅ P.obj x) (s : V ≅ Q.obj x),
      a.app (op x) (F.map r.inv.op u) = G.map s.inv.op v)
    (y : C) (t : U ≅ P.obj y) :
    ∃ w : V ≅ Q.obj y, G.map w.inv.op v = a.app (op y) (F.map t.inv.op u) := by
  obtain ⟨x,r,s,hs⟩ := h
  let e := P.preimageIso (r.symm ≪≫ t)
  refine ⟨s ≪≫ Q.mapIso e, ?_⟩
  have he : P.map e.inv ≫ r.inv = t.inv := by simp [e]
  have hu : F.map t.inv.op u = F.map (P.map e.inv).op (F.map r.inv.op u) := by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, he]
  have hv : G.map (s ≪≫ Q.mapIso e).inv.op v =
      G.map (Q.map e.inv).op (G.map s.inv.op v) := by
    rw [← ConcreteCategory.comp_apply, ← G.map_comp, ← op_comp]
    rfl
  rw [hu, hv, ← hs]
  exact (NatTrans.naturality_apply a e.inv.op (F.map r.inv.op u)).symm

end HodgeAtoms.Stack
