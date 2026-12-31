module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.chart_unit_on_open

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be an integral scheme and `h` a nonzero element of its function field. Then there is
a nonempty affine open `V` of `X` and a unit `a` of `Γ(V, ⊤)` whose pullback along every dominant
morphism `p : D ⟶ V` from an integral scheme has germ `(p ≫ V.ι)^* h` in `k(D)`, and such that
whenever `(q ≫ V.ι)^* h = (p ≫ V.ι)^* h * germ c` in `k(D)` for dominant `p q : D ⟶ V` and
`c : Γ(D, ⊤)`, one has `q^* a = p^* a * c` on global sections. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.integral_chart_unit_descent"]
theorem integralChartUnitDescent {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    {h : X.functionField} (hh : h ≠ 0) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : Nonempty V)
      (a : (Γ(V.toScheme, ⊤))ˣ),
      (∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] (p : D ⟶ V.toScheme) [IsDominant p],
        D.germToFunctionField ⊤ (p.appTop (a : Γ(V.toScheme, ⊤))) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap (p ≫ V.ι)) h) ∧
      (∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] (p q : D ⟶ V.toScheme)
        [IsDominant p] [IsDominant q] (c : Γ(D, ⊤)),
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (q ≫ V.ι)) h =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap (p ≫ V.ι)) h *
            D.germToFunctionField ⊤ c →
        q.appTop (a : Γ(V.toScheme, ⊤)) = p.appTop (a : Γ(V.toScheme, ⊤)) * c) := by
  obtain ⟨V, hVaff, a0, hVne, hgerm, haunit⟩ :=
    AlgebraicGeometry.exists_isUnit_germ_eq X h hh
  obtain ⟨au, rfl⟩ := haunit
  obtain ⟨a, ha⟩ := chartUnitOnOpen V au hgerm
  exact ⟨V, hVaff, hVne, a, ha⟩

end HodgeAtoms.Stack
