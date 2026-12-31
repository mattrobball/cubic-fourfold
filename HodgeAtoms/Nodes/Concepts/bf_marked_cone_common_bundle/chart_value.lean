module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Basic

public section
open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- Compute the unique section contributed by a chart point, before moving it to the test. -/
theorem markedChartValue {C : Type*} [Category* C]
    {M D E : Cᵒᵖ ⥤ AddCommGrpCat.{1}}
    (h : M ≅ D) (b : M ⟶ E) {U V : C} (v : D.obj (op U)) (m : E.obj (op V)) :
    (∃ (ρ : U ≅ V) (u : M.obj (op V)),
      v = D.map ρ.hom.op (h.hom.app (op V) u) ∧ b.app (op V) u = m) ↔
      ∃ ρ : U ≅ V, E.map ρ.inv.op (b.app (op U) (h.inv.app (op U) v)) = m := by
  have eq (ρ : U ≅ V) :
      E.map ρ.inv.op (b.app (op U) (h.inv.app (op U) v)) =
        b.app (op V) (h.inv.app (op V) (D.map ρ.inv.op v)) := by
    rw [← NatTrans.naturality_apply b, ← NatTrans.naturality_apply h.inv]
  constructor
  · rintro ⟨ρ,u,rfl,rfl⟩
    refine ⟨ρ, ?_⟩
    have hc : D.map ρ.inv.op (D.map ρ.hom.op (h.hom.app (op V) u)) =
        h.hom.app (op V) u := by
      rw [← ConcreteCategory.comp_apply, ← D.map_comp, ← op_comp, Iso.inv_hom_id,
        op_id, D.map_id]
      rfl
    rw [eq, hc]
    exact congrArg (fun w => b.app (op V) w)
      (ConcreteCategory.congr_hom (h.hom_inv_id_app (op V)) u)
  · rintro ⟨ρ,hm⟩
    refine ⟨ρ, h.inv.app (op V) (D.map ρ.inv.op v), ?_, (eq ρ).symm.trans hm⟩
    have hc : h.hom.app (op V) (h.inv.app (op V) (D.map ρ.inv.op v)) =
        D.map ρ.inv.op v := ConcreteCategory.congr_hom (h.inv_hom_id_app (op V)) _
    rw [hc,
      ← ConcreteCategory.comp_apply, ← D.map_comp, ← op_comp, Iso.hom_inv_id, op_id, D.map_id]
    rfl

end HodgeAtoms.Stack
