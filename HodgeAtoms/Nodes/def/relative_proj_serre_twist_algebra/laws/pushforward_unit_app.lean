module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

set_option profiler true in
/-- Applying a pushforward morphism to a section over an open below a chart inclusion is
applying the morphism itself to the same section over the preimage open. -/
theorem pushforward_map_app_apply {X Y : Scheme.{u}} {f : X ⟶ Y} {M N : X.Modules}
    (φ : M ⟶ N) (U : Y.Opens) (a : Γ((Scheme.Modules.pushforward f).obj M, U)) :
    ((Scheme.Modules.pushforward f).map φ).app U a = φ.app (f ⁻¹ᵁ U) a :=
  congrArg (fun ψ => ψ a) (Scheme.Modules.pushforward_map_app f φ U)

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
