module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normal_order
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.Basic

public section
open AlgebraicGeometry CategoryTheory Order

namespace HodgeAtoms.Stack

/-- On a compact dominant model the two regular parameters admit a
common finite divisor support and local units wherever their order is zero. -/
theorem regularSpecialization_divisorUnits {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian X]
    [CompactSpace X] (p : X ⟶ Y) [IsDominant p]
    (f g : Y.functionFieldˣ) (a b : ∀ y : Y, Y.presheaf.stalk y)
    (ha : ∀ y, algebraMap _ Y.functionField (a y) = f.val)
    (hb : ∀ y, algebraMap _ Y.functionField (b y) = g.val) :
    ∃ (S : Finset X) (_ : ∀ y ∈ S, coheight y = 1),
      (∀ y : X, X.ord (p.functionFieldMap f.val) y ≠ 0 ∨
        X.ord (p.functionFieldMap g.val) y ≠ 0 → y ∈ S) ∧
      ∃ (u v : ∀ y : S, (X.presheaf.stalk y.val)ˣ),
        (∀ y : S, X.ord (p.functionFieldMap f.val) y.val = 0 →
          algebraMap _ X.functionField (u y).val = p.functionFieldMap f.val) ∧
        (∀ y : S, X.ord (p.functionFieldMap g.val) y.val = 0 →
          algebraMap _ X.functionField (v y).val = p.functionFieldMap g.val) := by
  classical
  let h := (Stacks.Chow.finite_support_ord (p.functionFieldMap f.val)).union
    (Stacks.Chow.finite_support_ord (p.functionFieldMap g.val))
  let S := h.toFinset
  have hS : ∀ y ∈ S, coheight y = 1 := by
    intro y hy
    by_contra hn
    exact (h.mem_toFinset.mp hy).elim
      (fun e => e (Scheme.ord_eq_zero_of_coheight_neq_one hn _))
      (fun e => e (Scheme.ord_eq_zero_of_coheight_neq_one hn _))
  have lift (r : Y.functionFieldˣ) (c : ∀ y : Y, Y.presheaf.stalk y)
      (hc : ∀ y, algebraMap _ Y.functionField (c y) = r.val) :
      ∃ u : ∀ y : S, (X.presheaf.stalk y.val)ˣ,
        ∀ y : S, X.ord (p.functionFieldMap r.val) y.val = 0 →
          algebraMap _ X.functionField (u y).val = p.functionFieldMap r.val := by
    refine @Classical.axiomOfChoice (↥S) (fun y => (X.presheaf.stalk y.val)ˣ)
      (fun y u => X.ord (p.functionFieldMap r.val) y.val = 0 →
        algebraMap _ X.functionField u.val = p.functionFieldMap r.val) ?_
    intro y
    by_cases hy : X.ord (p.functionFieldMap r.val) y.val = 0
    · have unit := (regularSpecialization_normalOrder p y.val (hS _ y.property) r _ (hc _)).mp hy
      refine ⟨Units.map (p.stalkMap y.val).hom.toMonoidHom unit.unit, fun _ => ?_⟩
      exact (p.functionFieldMap_algebraMap_stalk y.val (c _)).symm.trans
        (congrArg p.functionFieldMap.hom (hc _))
    · exact ⟨1, fun e => (hy e).elim⟩
  obtain ⟨u, hu⟩ := lift f a ha
  obtain ⟨v, hv⟩ := lift g b hb
  exact ⟨S, hS, fun _ => h.mem_toFinset.mpr, u, v, hu, hv⟩

end HodgeAtoms.Stack
