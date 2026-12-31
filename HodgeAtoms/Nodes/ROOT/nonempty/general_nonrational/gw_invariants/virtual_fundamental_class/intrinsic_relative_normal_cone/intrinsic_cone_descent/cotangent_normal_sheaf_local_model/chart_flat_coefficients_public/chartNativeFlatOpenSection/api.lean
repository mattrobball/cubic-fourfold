module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection

/-!
# The canonical section over a flat test, when the two schemes are the same
-/

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- When the two schemes are the same, the canonical section over a flat test is the pullback of the section. -/
theorem chartNativeFlatOpenSection_rfl {U : Scheme.{0}} (W : Over U)
    (N : QuasicoherentSheaf U) (V : U.Opens) (o : IsOpenImmersion W.hom)
    (range : HEq W.hom.opensRange V) (s : N.obj.val.obj (op V)) (hV : (⊤ : W.left.Opens) ≤ W.hom ⁻¹ᵁ V) :
    chartNativeFlatOpenSection rfl W N V o range s = Scheme.Hom.pullbackSectionsLE W.hom N.obj V ⊤ hV s := by
  rfl

end HodgeAtoms.Stack
