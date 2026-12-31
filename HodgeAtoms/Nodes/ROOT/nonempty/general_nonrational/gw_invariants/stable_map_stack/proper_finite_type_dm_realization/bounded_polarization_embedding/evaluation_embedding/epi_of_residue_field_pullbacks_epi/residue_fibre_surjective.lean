module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_residue_field_pullbacks_epi.epi_point_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_residue_field_pullbacks_epi.fibre_naturality

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- If the pullback of a morphism of quasi-coherent modules to the residue field of a point is an
epimorphism, then the induced map on fibres `κ ⊗ M_x → κ ⊗ N_x` is surjective. -/
@[blueprint "residue_fibre_surjective_of_pullback_epi"]
theorem residueField_lTensor_stalkₗ_surjective_of_epi_pullback
    {X : Scheme.{u}} (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    (φ : M ⟶ N) (x : X)
    (h : Epi ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map φ)) :
    Function.Surjective
      ((φ.stalkₗ x).lTensor (IsLocalRing.ResidueField (X.presheaf.stalk x))) := by
  intro t
  obtain ⟨s, hs⟩ := surjective_app_top_of_epi_of_unique
    ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map φ)
    (Scheme.Modules.residueFieldPullbackSectionsEquiv x N t)
  obtain ⟨u, rfl⟩ := (Scheme.Modules.residueFieldPullbackSectionsEquiv x M).surjective s
  refine ⟨u, (Scheme.Modules.residueFieldPullbackSectionsEquiv x N).injective ?_⟩
  exact (residueFieldPullbackSectionsEquiv_lTensor_stalkₗ M N φ x u).trans hs

end HodgeAtoms
