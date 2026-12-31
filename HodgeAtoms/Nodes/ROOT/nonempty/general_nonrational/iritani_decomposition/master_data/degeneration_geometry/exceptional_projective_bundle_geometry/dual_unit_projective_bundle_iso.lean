module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
import TauCeti.AlgebraicGeometry.LineBundle.Dual

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

/-- The projective-bundle projection of the dual of the monoidal unit `𝒪_T`-module
sheaf is an isomorphism: the dual of the unit is an invertible sheaf, and the
projective bundle of an invertible sheaf is its base. -/
theorem dualUnit_projectiveBundlePi_isIso {T : Scheme.{0}}
    [(SheafOfModules.dual (𝟙_ T.Modules)).IsQuasicoherent] :
    IsIso (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual (𝟙_ T.Modules))) :=
  HodgeAtoms.invertibleSheaf_projectiveBundleπ_isIso
    ⟨SheafOfModules.dual (𝟙_ T.Modules), inferInstance⟩

end HodgeAtoms
