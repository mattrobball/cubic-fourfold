module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_twist_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.canonical_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change_private.helpers_0

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- Over an open subscheme where a quasi-coherent sheaf is free of rank `d + 1`, its
projective bundle is the pullback of standard projective space over the complex
numbers. The square over the base scheme is cartesian. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts.free_product"]
theorem exceptionalAnalyticCharts_freeProduct
    {Z : Scheme.{0}} (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (F : Z.Modules) [hF : F.IsQuasicoherent] (d : ℕ) (U : Z.Opens)
    (φ : (Scheme.Modules.restrictFunctor U.ι).obj F ≅
      SheafOfModules.free (Fin (d + 1))) :
    ∃ pr₁ : pullback (@Scheme.Modules.projectiveBundleπ Z F hF) U.ι ⟶
        ProjectiveSpace (Fin (d + 1)) (Spec (CommRingCat.of ℂ)),
      IsPullback pr₁ (pullback.snd (@Scheme.Modules.projectiveBundleπ Z F hF) U.ι)
        (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ))) (U.ι ≫ fZ) := by
  obtain ⟨hG, e1, he1⟩ := HodgeAtoms.projective_bundle_base_change U.ι F _
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F)
  have hfreeInst : (SheafOfModules.free (R := U.toScheme.ringCatSheaf)
      (Fin (d + 1))).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso φ hG
  let E2 := @HodgeAtoms.Stack.schemeProjectiveBundleMapIso U.toScheme
    (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin (d + 1)))
    ((Scheme.Modules.restrictFunctor U.ι).obj F) hfreeInst hG φ.symm
  have he2 : E2.hom ≫ @Scheme.Modules.projectiveBundleπ U.toScheme
        (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin (d + 1))) hfreeInst =
      @Scheme.Modules.projectiveBundleπ U.toScheme
        ((Scheme.Modules.restrictFunctor U.ι).obj F) hG :=
    @HodgeAtoms.Stack.schemeProjectiveBundleMapIso_hom_π U.toScheme _ _ hfreeInst hG φ.symm
  let D := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent
      U.toScheme).obj
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free U.toScheme
      (Fin (d + 1))).dual
  let dualIso : D.obj ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf)
      (Fin (d + 1)) :=
    TauCeti.SheafOfModules.dualFreeIso (R := U.toScheme.sheaf) (Fin (d + 1))
  let E3 := @HodgeAtoms.Stack.schemeProjectiveBundleMapIso U.toScheme D.obj
    (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin (d + 1)))
    D.property hfreeInst dualIso
  have he3 : E3.hom ≫ @Scheme.Modules.projectiveBundleπ U.toScheme D.obj D.property =
      @Scheme.Modules.projectiveBundleπ U.toScheme
        (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin (d + 1))) hfreeInst :=
    @HodgeAtoms.Stack.schemeProjectiveBundleMapIso_hom_π U.toScheme _ _ D.property
      hfreeInst dualIso
  let eCan := (Over.forget U.toScheme).mapIso
    (canonicalProjectiveSpaceBundleComparison (Fin (d + 1)) U.toScheme)
  have hπcan : eCan.hom ≫ @Scheme.Modules.projectiveBundleπ U.toScheme D.obj D.property =
      ProjectiveSpace.toBase (Fin (d + 1)) U.toScheme :=
    Over.w _
  have hg2 : E2.inv ≫ @Scheme.Modules.projectiveBundleπ U.toScheme
        ((Scheme.Modules.restrictFunctor U.ι).obj F) hG =
      @Scheme.Modules.projectiveBundleπ U.toScheme
        (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin (d + 1))) hfreeInst := by
    rw [← he2, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hg3 : E3.inv ≫ @Scheme.Modules.projectiveBundleπ U.toScheme
        (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin (d + 1))) hfreeInst =
      @Scheme.Modules.projectiveBundleπ U.toScheme D.obj D.property := by
    rw [← he3, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let E5 := projectiveSpaceBaseChangeIso d (U.ι ≫ fZ)
  have he5 : E5.hom ≫ ProjectiveSpace.toBase (Fin (d + 1)) U.toScheme =
      pullback.snd (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
        (U.ι ≫ fZ) :=
    projectiveSpaceBaseChangeIso_hom_over d _
  have hEinv : (e1.symm ≪≫ E2 ≪≫ E3 ≪≫ eCan.symm ≪≫ E5.symm).inv ≫
        pullback.snd (@Scheme.Modules.projectiveBundleπ Z F hF) U.ι =
      pullback.snd (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
        (U.ι ≫ fZ) := by
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, he1, hg2, hg3, hπcan, he5]
  refine ⟨(e1.symm ≪≫ E2 ≪≫ E3 ≪≫ eCan.symm ≪≫ E5.symm).hom ≫
    pullback.fst (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
      (U.ι ≫ fZ), ?_⟩
  have hpb : IsPullback
      (pullback.fst (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
        (U.ι ≫ fZ))
      (pullback.snd (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
        (U.ι ≫ fZ))
      (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ))) (U.ι ≫ fZ) :=
    IsPullback.of_hasPullback _ _
  exact hpb.of_iso (e1.symm ≪≫ E2 ≪≫ E3 ≪≫ eCan.symm ≪≫ E5.symm).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [Category.assoc])
    (by simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]; exact hEinv.symm)
    (by simp) (by simp)

end HodgeAtoms
