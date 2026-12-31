module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The inverse of `P(A) -> C` followed by the chart identification is the inverse
rank-one comparison. -/
@[blueprint "sigma_bridge_prep_hinvA"]
theorem sigmaBridge_prepHinvA {C : Scheme.{u}}
    (Aobj : C.Modules) [Aobj.IsQuasicoherent]
    (hAiso : IsIso Aobj.projectiveBundleπ)
    (hAinv : SheafOfModules.isInvertible C Aobj) :
    inv Aobj.projectiveBundleπ ≫
        (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj ⟨Aobj, inferInstance⟩).hom =
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne
        ⟨Aobj, inferInstance⟩).inv := by
  haveI : SheafOfModules.isInvertible C Aobj := hAinv
  haveI : IsIso Aobj.projectiveBundleπ := hAiso
  haveI : IsIso (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection C Aobj) := inferInstance
  have hToBaseA := HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase
    ⟨Aobj, inferInstance⟩
  rw [← TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection_def] at hToBaseA
  have hinvA : inv Aobj.projectiveBundleπ ≫
        (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj ⟨Aobj, inferInstance⟩).hom =
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne
        ⟨Aobj, inferInstance⟩).inv := by
    have hinvF0 : (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj ⟨Aobj, inferInstance⟩).inv ≫
          Aobj.projectiveBundleπ =
        TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection C Aobj :=
      (Iso.inv_comp_eq _).mpr hToBaseA.symm
    have h2 : TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection C Aobj ≫ (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne
          ⟨Aobj, inferInstance⟩).inv = 𝟙 _ :=
      (congrArg (· ≫ (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne ⟨Aobj, inferInstance⟩).inv)
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne_hom ⟨Aobj, inferInstance⟩).symm).trans
        (Iso.hom_inv_id (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne ⟨Aobj, inferInstance⟩))
    have hchart : (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj ⟨Aobj, inferInstance⟩).hom = Aobj.projectiveBundleπ ≫ (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne
          ⟨Aobj, inferInstance⟩).inv := by
      apply (cancel_epi (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj ⟨Aobj, inferInstance⟩).inv).mp
      rw [Iso.inv_hom_id]
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne
          ⟨Aobj, inferInstance⟩).inv) hinvF0).trans h2)).symm
    rw [hchart]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.rankOne ⟨Aobj, inferInstance⟩).inv)
        (IsIso.inv_hom_id Aobj.projectiveBundleπ)).trans (Category.id_comp _))
  exact hinvA

end HodgeAtoms
