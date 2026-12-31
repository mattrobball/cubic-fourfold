module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_point_twist
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_point_twist

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
  AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The underlying morphism of `schemeTensorTwistPointIso` is the inverse of the
projective-bundle map over the identity induced by the dual-of-tensor comparison,
followed by the scheme twist isomorphism. -/
theorem schemeTensorTwistPointIso_hom {T : Scheme.{u}}
    (EF EL EFl : FiniteLocallyFreeSheaf T)
    (hEL : ∀ t, EL.rank t = 1)
    (ψ : EFl ≅ EF ⊗ EL) :
    (schemeTensorTwistPointIso EF EL EFl hEL ψ).hom =
      @CategoryTheory.inv _ _ _ _
        (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) EFl.dual.obj
          (EF.dual.obj ⊗ EL.dual.obj) _ _
          (((Scheme.Modules.pullbackId T).app EFl.dual.obj ≪≫
            ((Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
                ((FiniteLocallyFreeSheaf.dualFunctor.mapIso ψ.op).symm ≪≫
                  finiteLocallyFree_dualTensorIso EF EL)) ≪≫
              (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι
                EF.dual EL.dual).symm).hom) (IsIso.epi_of_iso _))
        ((projectiveBundleMap_ofIso_isPullback (𝟙 T) EFl.dual.obj
            (EF.dual.obj ⊗ EL.dual.obj)
            ((Scheme.Modules.pullbackId T).app EFl.dual.obj ≪≫
              ((Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
                  ((FiniteLocallyFreeSheaf.dualFunctor.mapIso ψ.op).symm ≪≫
                    finiteLocallyFree_dualTensorIso EF EL)) ≪≫
                (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι
                  EF.dual EL.dual).symm)).isIso_fst_of_isIso
          ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩) ≫
        (schemeProjectiveBundleTwistIso T EF.dual.obj
          ⟨EL.dual.obj,
            (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one EL.dual).mpr
              (fun t => by
                rw [FiniteLocallyFreeSheaf.rank_dual_apply]
                exact hEL t)⟩).hom := by rfl

end HodgeAtoms.Stack
