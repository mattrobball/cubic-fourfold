module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_local

public section

open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Pull back a global ideal representative together with its conormal class. -/
theorem conormalCartesianMap_app_top {U V S T : Scheme.{u}} {i : U ⟶ S} {j : V ⟶ T}
    [IsClosedImmersion i] [IsClosedImmersion j] {a : V ⟶ U} {b : T ⟶ S}
    (sq : IsPullback j a b i) (σ : Γ(i.ker.sheaf, ⊤)) :
    ∃ τ : Γ(j.ker.sheaf, ⊤),
      j.ker.sheafι.app ⊤ τ = b.appTop (i.ker.sheafι.app ⊤ σ) ∧
      (conormalCartesianMap sq).app ⊤
        (a.pullbackSections i.conormal.obj ⊤
          (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤ (i.pullbackSections i.ker.sheaf ⊤ σ))) =
        Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤ (j.pullbackSections j.ker.sheaf ⊤ τ) := by
  obtain ⟨τ, hτ, h⟩ := conormalCartesianMap_app_pullbackSectionsLE_cart sq ⊤ σ
  rw [Scheme.Hom.appLE_eq_app] at hτ
  refine ⟨τ, hτ, ?_⟩
  have hh := h ⊤ le_rfl le_rfl
  simpa only [Scheme.Hom.preimage_top, Scheme.Hom.pullbackSectionsLE_top] using hh

end HodgeAtoms
