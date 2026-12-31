module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible_public.ideal_dual_is_invertible

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalClosed
open scoped AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The divisor line bundle of an effective Cartier ideal datum `I` on any scheme `X`,
with underlying module the internal Hom from Hironaka's `I.toModules` to `O_X`.
This presentation is the target of the section obtained by transposing the inclusion
`I.toSubmodule.ι` under the internal-Hom adjunction. Its invertibility is transported
from the dual of TauCeti's invertible ideal sheaf via `sheafToModulesIso`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf"]
noncomputable def «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
    {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartierIdeal I) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
  ⟨(ihom I.toModules).obj (SheafOfModules.unit X.ringCatSheaf),
    «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible»
      I hI⟩

end HodgeAtoms
