module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normal_order
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.FiniteType

public section

open AlgebraicGeometry CategoryTheory Order

namespace HodgeAtoms.Stack

/-- Selecting the strict components through a point of the common zero
scheme selects whole normalization fibres. Contributions outside them
either have zero order or miss the evaluation point. -/
theorem regularSpecialization_strictSelect {K : Type} [Field K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian X]
    (p : X ⟶ Y) [IsFinite p] [IsDominant p] (k : Y ⟶ Spec (.of K)) [LocallyOfFiniteType k]
    (g s : Y.functionFieldˣ) (a b : ∀ y : Y, Y.presheaf.stalk y)
    (ha : ∀ y, algebraMap _ Y.functionField (a y) = g.val)
    (hb : ∀ y, algebraMap _ Y.functionField (b y) = s.val)
    (S : Finset X) (hS : ∀ x ∈ S, coheight x = 1)
    (hs : ∀ x : X, X.ord (p.functionFieldMap s.val) x ≠ 0 → x ∈ S)
    (w : Y) {I : Type} (d : I → Y)
    (hd : ∀ y, y ∈ Set.range d ↔
      coheight y = 1 ∧ IsUnit (a y) ∧ ¬ IsUnit (b y) ∧ w ∈ closure {y}) :
    (∃ sel : ∀ h, {y : X // p y = d h} → S,
      (∀ h y, (sel h y).val = y.val) ∧
      (∀ h y, X.ord (p.functionFieldMap g.val) (sel h y).val = 0)) ∧
    ∀ y : S, p y.val ∉ Set.range d → X.ord (p.functionFieldMap g.val) y.val = 0 →
      X.ord (p.functionFieldMap s.val) y.val = 0 ∨ w ∉ closure {p y.val} := by
  have := IsSchemeTheoreticallyDominant.of_isDominant p
  have eq (x : X) (hx : coheight x = 1) : p x ∈ Set.range d ↔
      X.ord (p.functionFieldMap g.val) x = 0 ∧ X.ord (p.functionFieldMap s.val) x ≠ 0 ∧
      w ∈ closure {p x} := by
    rw [hd, p.coheight_apply_eq K k, hx, eq_self, true_and,
      regularSpecialization_normalOrder p x hx g _ (ha _), ne_eq,
      regularSpecialization_normalOrder p x hx s _ (hb _)]
  constructor
  · have mem (h : I) (y : {y : X // p y = d h}) : p y.val ∈ Set.range d := ⟨h, y.property.symm⟩
    have cod (h : I) (y : {y : X // p y = d h}) : coheight y.val = 1 := by
      rw [← p.coheight_apply_eq K k]
      exact ((hd _).mp (mem h y)).1
    exact ⟨fun h y => ⟨y.val, hs _ ((eq _ (cod h y)).mp (mem h y)).2.1⟩,
      fun _ _ => rfl, fun h y => ((eq _ (cod h y)).mp (mem h y)).1⟩
  · intro y hy hg
    exact or_iff_not_imp_left.mpr fun hn hw => hy ((eq _ (hS _ y.property)).mpr ⟨hg, hn, hw⟩)

end HodgeAtoms.Stack
