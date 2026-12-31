module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_scheme_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
  AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The twist isomorphism of scheme projective bundles from an isomorphism
`ψ : EFl ≅ EF ⊗ EL` with `EL` of rank one: the bundle of lines in `EFl^∨` is
identified with the bundle of lines in `EF^∨` by tensoring lines with `EL^∨`,
through the dual-of-tensor comparison and the scheme twist isomorphism. -/
noncomputable def schemeTensorTwistPointIso {T : Scheme.{u}}
    (EF EL EFl : FiniteLocallyFreeSheaf T)
    (hEL : ∀ t, EL.rank t = 1)
    (ψ : EFl ≅ EF ⊗ EL) :
    EFl.dual.obj.projectiveBundle ≅ EF.dual.obj.projectiveBundle :=
  let θ : EFl.dual.obj ≅ (EF.dual ⊗ EL.dual).obj :=
    (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
        ((FiniteLocallyFreeSheaf.dualFunctor.mapIso ψ.op).symm ≪≫
            finiteLocallyFree_dualTensorIso EF EL) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι EF.dual EL.dual).symm
  let D := EFl.dual.obj
  let D' := EF.dual.obj ⊗ EL.dual.obj
  let eθ : (Scheme.Modules.pullback (𝟙 T)).obj D ≅ D' :=
    (Scheme.Modules.pullbackId T).app D ≪≫ θ
  let k := @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D D' _ _ eθ.hom
    (IsIso.epi_of_iso _)
  letI : IsIso k :=
    (projectiveBundleMap_ofIso_isPullback (𝟙 T) D D' eθ).isIso_fst_of_isIso
      ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  let θB : D'.projectiveBundle ≅ D.projectiveBundle := asIso k
  let KL : TauCeti.AlgebraicGeometry.InvertibleSheaf T :=
    ⟨EL.dual.obj, (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one EL.dual).mpr
      (fun t => by
        rw [FiniteLocallyFreeSheaf.rank_dual_apply]
        exact hEL t)⟩
  letI : EF.dual.obj.IsLocallyFree := EF.dual.property.1
  letI : EF.dual.obj.IsQuasicoherent := inferInstanceAs EF.dual.obj.IsQuasicoherent
  θB.symm ≪≫ schemeProjectiveBundleTwistIso T EF.dual.obj KL

/-- The hom of a trans composition with a pullback-along-identity app is the
composite of the hom's app with the second hom. -/
theorem pullbackId_app_trans_hom {T : Scheme.{u}} {D D₂ : T.Modules}
    (θ : D ≅ D₂) :
    (((Scheme.Modules.pullbackId T).app D ≪≫ θ).hom) =
      (Scheme.Modules.pullbackId T).hom.app D ≫ θ.hom := rfl

end HodgeAtoms.Stack
