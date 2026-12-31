module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_residue_field_pullbacks_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.geometric_fiber_epi_implies_residue_field_pullback_epi

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- A morphism of quasi-coherent sheaves of modules with finite-type target is an epimorphism
whenever its pullback to every geometric fibre of a morphism `π : X ⟶ S` is an epimorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_geometric_fiber_epi"]
theorem epi_of_geometricFiber_epi
    {X S : Scheme.{u}} (π : X ⟶ S) (M N : X.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] [N.IsFiniteType]
    (φ : M ⟶ N)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      Epi ((Scheme.Modules.pullback (pullback.fst π s)).map φ)) :
    Epi φ := by
  classical
  apply HodgeAtoms.epi_of_residueField_pullbacks_epi M N φ
  intro x
  exact HodgeAtoms.geometric_fiber_epi_implies_residue_field_pullback_epi π M N φ h x

end HodgeAtoms
