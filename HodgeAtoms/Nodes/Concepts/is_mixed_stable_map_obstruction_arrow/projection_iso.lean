module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_naturality


public noncomputable section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)


/-- Invertibility of the derived projection morphism is unchanged when the
coefficient object is replaced by an isomorphic object. -/
theorem canonicalProjectionMorphism_iso_left
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (H H' : D[U]) (K : D[M]) (e : H ≅ H')
    (h : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H K)) :
    IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H' K) := by
  let γ := canonicalProjectionMorphism (Ret[M]) (Ret[U])
    (inducedEtaleRingedToposMorphism π hM hU)
  have hi : IsIso (γ.1 H K) := h
  exact IsIso.of_isIso_fac_left (γ.2.2.1 e.hom K).symm

end HodgeAtoms.Stack
