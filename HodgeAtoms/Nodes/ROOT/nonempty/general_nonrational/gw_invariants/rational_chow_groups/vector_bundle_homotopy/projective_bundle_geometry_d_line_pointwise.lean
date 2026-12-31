module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback_map_id
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Over free schemes: along a section `s'` of `P(E')` the two tautological lines agree inside
`E`. -/
theorem exists_line_iso_at_section {T : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T) (θ : E' ⟶ E)
    (φ : (Scheme.Modules.pullback (𝟙 T)).obj (dualQuasicoherent E).obj ⟶ (dualQuasicoherent E').obj)
    (hE : Epi φ)
    (hφ : φ = (Scheme.Modules.pullbackId T).hom.app (dualQuasicoherent E).obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map θ.op).hom)
    (s' : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E').obj : T.Modules))
    (hs : s' ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E').obj : T.Modules) = 𝟙 T)
    (s : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (hs2 : s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules) = 𝟙 T)
    (hss : s = s' ≫ @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) (dualQuasicoherent E).obj
      (dualQuasicoherent E').obj (dualQuasicoherent E).property (dualQuasicoherent E').property φ hE) :
    ∃ e : (FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E))) ≅
        (FiniteLocallyFreeSheaf.pullback s').obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E'))),
      e.hom.hom ≫ (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s' _) ≫
          (Scheme.Modules.pullback s').map (schemeTautologicalIncl E') ≫
          (Scheme.Modules.pullbackComp s' _).hom.app E'.obj ≫
          (Scheme.Modules.pullbackCongr hs).hom.app E'.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E'.obj) ≫ θ.hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s _) ≫
          (Scheme.Modules.pullback s).map (schemeTautologicalIncl E) ≫
          (Scheme.Modules.pullbackComp s _).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr hs2).hom.app E.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E.obj := by
  subst hss
  have hsq := @schemeTautologicalIncl_id_epi_compat T E E' θ φ hE hφ
  have h := isInclSquare_pullback_section E E' θ _ _ _ _ _ _ _ _ _ hsq s' hs hs2
  let eL := @schemeTautologicalLine_id_epi T (dualQuasicoherent E) (dualQuasicoherent E') φ hE
  let e := (FiniteLocallyFreeSheaf.pullbackComp s' (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
      (dualQuasicoherent E).obj (dualQuasicoherent E').obj (dualQuasicoherent E).property
      (dualQuasicoherent E').property φ hE)).symm.app _ ≪≫
    (FiniteLocallyFreeSheaf.pullback s').mapIso eL
  refine ⟨e, ?_⟩
  have key : ∀ {A B : FiniteLocallyFreeSheaf T} (e : A ≅ B) {C : T.Modules} (a : A.obj ⟶ C)
      (b : B.obj ⟶ C), b = e.inv.hom ≫ a → e.hom.hom ≫ b = a := by
    intro A B e C a b hab
    rw [hab, ← Category.assoc]
    exact (congrArg (· ≫ a) (congrArg (·.hom) e.hom_inv_id)).trans (Category.id_comp a)
  refine key e _ _ ?_
  simp only [Category.assoc]
  rw [← h]
  simp only [e, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv,
    ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

end HodgeAtoms.Stack
