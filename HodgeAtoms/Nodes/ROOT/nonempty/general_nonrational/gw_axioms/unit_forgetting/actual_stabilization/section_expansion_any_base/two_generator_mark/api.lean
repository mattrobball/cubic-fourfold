module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_mark
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module_mark
import TauCeti.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

public section

namespace HodgeAtoms.Stack

universe u

/-- In the chart basis the relation is (-a, X) and the two dual generators
have coordinates (1, 0) and (-1, 1). -/
theorem markExpansionModule_chartPresentation (A : Type u) [CommRing A] (a : A) :
    ∃ e : expansionModule (Polynomial A) (Ideal.span {Polynomial.X - Polynomial.C a})
          (Ideal.span {Polynomial.X}) ≃ₗ[Polynomial A]
        (Fin 2 → Polynomial A) ⧸
          markRelationSubmodule A a,
      (∀ c : A,
        ∃ α : (Ideal.span {Polynomial.X - Polynomial.C a} : Ideal (Polynomial A)) →ₗ[Polynomial A]
            Polynomial A,
          α ⟨Polynomial.X - Polynomial.C a, Submodule.mem_span_singleton_self _⟩ = Polynomial.C c ∧
          e (expansionModuleE1 (Polynomial A)
              (Ideal.span {Polynomial.X - Polynomial.C a})
              (Ideal.span {Polynomial.X}) α) =
            Submodule.Quotient.mk
              (![Polynomial.C c, (0 : Polynomial A)] : Fin 2 → Polynomial A)) ∧
      (∀ c : A,
        ∃ β : (Ideal.span {Polynomial.X} : Ideal (Polynomial A)) →ₗ[Polynomial A]
            Polynomial A,
          β ⟨Polynomial.X, Submodule.mem_span_singleton_self _⟩ = Polynomial.C c ∧
          e (expansionModuleE2 (Polynomial A)
              (Ideal.span {Polynomial.X - Polynomial.C a})
              (Ideal.span {Polynomial.X}) β) =
            Submodule.Quotient.mk
              (![-Polynomial.C c, Polynomial.C c] : Fin 2 → Polynomial A)) := by
  obtain ⟨e, h₁, h₂⟩ := markExpansionModule_presentation A a
  let T : (Fin 2 → Polynomial A) ≃ₗ[Polynomial A] (Fin 2 → Polynomial A) :=
    { toFun := fun v => ![v 0 - v 1, v 1]
      invFun := fun w => ![w 0 + w 1, w 1]
      left_inv := by intro v; funext i; fin_cases i <;> simp
      right_inv := by intro v; funext i; fin_cases i <;> simp
      map_add' := by intro v w; funext i; fin_cases i <;> simp; abel
      map_smul' := by intro r v; funext i; fin_cases i <;> simp [mul_sub] }
  let v : Fin 2 → Polynomial A := ![Polynomial.X - Polynomial.C a, Polynomial.X]
  have hT : T.toLinearMap v = ![-Polynomial.C a, Polynomial.X] := by
    change ![Polynomial.X - Polynomial.C a - Polynomial.X, Polynomial.X] = _
    funext i
    fin_cases i <;> simp
  have hmap : (Submodule.span (Polynomial A) {v}).map T.toLinearMap =
      markRelationSubmodule A a := by
    rw [Submodule.map_span_singleton, hT]
    rfl
  refine ⟨e.trans (Submodule.Quotient.equiv _ _ T hmap), ?_, ?_⟩
  · intro c
    obtain ⟨α, hα, h⟩ := h₁ c
    refine ⟨α, hα, ?_⟩
    rw [LinearEquiv.trans_apply, h, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
    change Submodule.Quotient.mk ![Polynomial.C c - 0, (0 : Polynomial A)] = _
    rw [sub_zero]
  · intro c
    obtain ⟨β, hβ, h⟩ := h₂ c
    refine ⟨β, hβ, ?_⟩
    rw [LinearEquiv.trans_apply, h, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
    change Submodule.Quotient.mk ![0 - Polynomial.C c, Polynomial.C c] = _
    rw [zero_sub]

end HodgeAtoms.Stack
