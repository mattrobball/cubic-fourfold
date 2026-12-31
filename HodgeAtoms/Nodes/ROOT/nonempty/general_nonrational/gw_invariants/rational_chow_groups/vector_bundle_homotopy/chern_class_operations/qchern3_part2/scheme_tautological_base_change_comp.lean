module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_pullback_coherence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_o1_base_change_spec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_o1_base_change_comp_quotient

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Uniqueness of `schemeTautologicalO1BaseChange`. -/
private theorem schemeTautologicalO1BaseChange_unique
    {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj)
    (ψ : (InvertibleSheaf.pullback
        (@Scheme.Modules.projectiveBundleMap.{u} T T' g
          D.obj D'.obj D.property D'.property
          e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e)))).obj
        (schemeTautologicalO1 D) ≅ schemeTautologicalO1 D')
    (hψ :
      let f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
          Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
        @Scheme.Modules.projectiveBundleMap.{u} T T' g
          D.obj D'.obj D.property D'.property
          e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
      let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
      let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
      let hsq : f ≫ π = π' ≫ g :=
        (projectiveBundleMap_ofIso_isPullback g D.obj D'.obj e).w
      (Scheme.Modules.pullbackComp π' g).hom.app D.obj ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp f π).inv.app D.obj ≫
        (Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm ≫
        ψ.hom.hom =
      (Scheme.Modules.pullback π').map e.hom ≫ schemeQuasicoherentDegreeOneQuotient D') :
    ψ = schemeTautologicalO1BaseChange g D D' e :=
  (schemeTautologicalO1_quasicoherentBaseChange_exists g D D' e).choose_spec.2 ψ hψ

/-- Composition law for `schemeTautologicalO1BaseChange` along composable base maps. -/
theorem schemeTautologicalO1BaseChange_comp
    {T'' T' T : Scheme.{u}} (h : T'' ⟶ T') (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T') (D'' : QuasicoherentSheaf T'')
    (e₁ : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj)
    (e₂ : (Scheme.Modules.pullback h).obj D'.obj ≅ D''.obj) :
    let e₁₂ : (Scheme.Modules.pullback (h ≫ g)).obj D.obj ≅ D''.obj :=
      (Scheme.Modules.pullbackComp h g).symm.app D.obj ≪≫
        (Scheme.Modules.pullback h).mapIso e₁ ≪≫ e₂
    let f₁ : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T' g
      D.obj D'.obj D.property D'.property e₁.hom
      (@IsIso.epi_of_iso _ _ _ _ e₁.hom (Iso.isIso_hom e₁))
    let f₂ : Scheme.Modules.projectiveBundle (D''.obj : T''.Modules) ⟶
        Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T' T'' h
      D'.obj D''.obj D'.property D''.property e₂.hom
      (@IsIso.epi_of_iso _ _ _ _ e₂.hom (Iso.isIso_hom e₂))
    let f₁₂ : Scheme.Modules.projectiveBundle (D''.obj : T''.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T'' (h ≫ g)
      D.obj D''.obj D.property D''.property e₁₂.hom
      (@IsIso.epi_of_iso _ _ _ _ e₁₂.hom (Iso.isIso_hom e₁₂))
    let hf : f₂ ≫ f₁ = f₁₂ := by
      have he₁ : Epi e₁.hom := @IsIso.epi_of_iso _ _ _ _ e₁.hom (Iso.isIso_hom e₁)
      have he₂ : Epi e₂.hom := @IsIso.epi_of_iso _ _ _ _ e₂.hom (Iso.isIso_hom e₂)
      have he₁₂ : Epi e₁₂.hom := @IsIso.epi_of_iso _ _ _ _ e₁₂.hom (Iso.isIso_hom e₁₂)
      exact @projectiveBundleMap_comp_pullback_universe T T' T'' h g D.obj D'.obj D''.obj
        D.property D'.property D''.property e₁.hom e₂.hom he₁ he₂ he₁₂
    invertiblePullbackCongr hf.symm (schemeTautologicalO1 D) ≪≫
      (InvertibleSheaf.pullbackComp f₂ f₁).symm.app (schemeTautologicalO1 D) ≪≫
      (InvertibleSheaf.pullback f₂).mapIso (schemeTautologicalO1BaseChange g D D' e₁) ≪≫
      schemeTautologicalO1BaseChange h D' D'' e₂ =
    schemeTautologicalO1BaseChange (h ≫ g) D D'' e₁₂ := by
  intro e₁₂ f₁ f₂ f₁₂ hf
  let π : Scheme.Modules.projectiveBundle (D.obj : T.Modules) ⟶ T :=
    Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
  let π' : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶ T' :=
    Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
  let π'' : Scheme.Modules.projectiveBundle (D''.obj : T''.Modules) ⟶ T'' :=
    Scheme.Modules.projectiveBundleπ (D''.obj : T''.Modules)
  let hsq₁ : f₁ ≫ π = π' ≫ g := (projectiveBundleMap_ofIso_isPullback g D.obj D'.obj e₁).w
  let hsq₂ : f₂ ≫ π' = π'' ≫ h := (projectiveBundleMap_ofIso_isPullback h D'.obj D''.obj e₂).w
  let hsq₁₂ : f₁₂ ≫ π = π'' ≫ (h ≫ g) :=
    (projectiveBundleMap_ofIso_isPullback (h ≫ g) D.obj D''.obj e₁₂).w
  let φ₁ := schemeTautologicalO1BaseChange g D D' e₁
  let φ₂ := schemeTautologicalO1BaseChange h D' D'' e₂
  apply schemeTautologicalO1BaseChange_unique (h ≫ g) D D'' e₁₂
  change (Scheme.Modules.pullbackComp π'' (h ≫ g)).hom.app D.obj ≫
      (Scheme.Modules.pullbackCongr hsq₁₂.symm).hom.app D.obj ≫
      (Scheme.Modules.pullbackComp f₁₂ π).inv.app D.obj ≫
      (Scheme.Modules.pullback f₁₂).map (schemeQuasicoherentDegreeOneQuotient D) ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj f₁₂ (schemeTautologicalO1 D)).symm ≫
      (((invertiblePullbackCongr hf.symm (schemeTautologicalO1 D)).hom.hom) ≫
        ((InvertibleSheaf.pullbackComp f₂ f₁).inv.app (schemeTautologicalO1 D)).hom ≫
        ((InvertibleSheaf.pullback f₂).map φ₁.hom).hom ≫
        φ₂.hom.hom) =
    (Scheme.Modules.pullback π'').map e₁₂.hom ≫ schemeQuasicoherentDegreeOneQuotient D''
  have hcongr_nat := (Scheme.Modules.pullbackCongr hf.symm).hom.naturality
    (schemeQuasicoherentDegreeOneQuotient D)
  have hcomp_nat := (Scheme.Modules.pullbackComp f₂ f₁).inv.naturality
    (schemeQuasicoherentDegreeOneQuotient D)
  simp only [invertiblePullbackCongr_hom_hom,
    InvertibleSheaf.pullbackComp_inv_app_hom, InvertibleSheaf.pullback_map,
    Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.assoc]
  rw [show ((Scheme.Modules.pullbackCongr hf.symm).app (schemeTautologicalO1 D).obj).hom =
      (Scheme.Modules.pullbackCongr hf.symm).hom.app (schemeTautologicalO1 D).obj from rfl]
  rw [← Category.assoc ((Scheme.Modules.pullback f₁₂).map _), hcongr_nat,
    Category.assoc ((Scheme.Modules.pullbackCongr hf.symm).hom.app _),
    ← Category.assoc ((Scheme.Modules.pullback (f₂ ≫ f₁)).map _), hcomp_nat]
  have hL := schemeTautologicalO1BaseChange_comp_quotient h g D D' D'' e₁ e₂
  have hgoal_eq : (Scheme.Modules.pullback f₂).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj f₁ (schemeTautologicalO1 D)).symm) =
      eqToHom (by simp only [Functor.comp_obj, InvertibleSheaf.pullback_obj_obj]) := by
    change (Scheme.Modules.pullback f₂).map (𝟙 _) = 𝟙 _
    exact (Scheme.Modules.pullback f₂).map_id _
  have hgoal_eq2 : eqToHom (InvertibleSheaf.pullback_obj_obj f₂
      (schemeTautologicalO1 D')).symm = 𝟙 _ := rfl
  have hL' : (Scheme.Modules.pullbackComp π'' (h ≫ g)).hom.app D.obj ≫
        (Scheme.Modules.pullbackCongr hsq₁₂.symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp f₁₂ π).inv.app D.obj ≫
        (Scheme.Modules.pullbackCongr hf.symm).hom.app ((Scheme.Modules.pullback π).obj D.obj) ≫
        (Scheme.Modules.pullbackComp f₂ f₁).inv.app ((Scheme.Modules.pullback π).obj D.obj) ≫
        (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullback f₁).map
          (schemeQuasicoherentDegreeOneQuotient D)) ≫
        eqToHom (by rfl) ≫
        (Scheme.Modules.pullback f₂).map φ₁.hom.hom ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f₂ (schemeTautologicalO1 D')).symm ≫
        φ₂.hom.hom =
      (Scheme.Modules.pullback π'').map e₁₂.hom ≫ schemeQuasicoherentDegreeOneQuotient D'' := by
    have hL2 : (Scheme.Modules.pullbackComp π'' (h ≫ g)).hom.app D.obj ≫
        (Scheme.Modules.pullbackCongr hsq₁₂.symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp f₁₂ π).inv.app D.obj ≫
        (Scheme.Modules.pullbackCongr hf.symm).hom.app ((Scheme.Modules.pullback π).obj D.obj) ≫
        (Scheme.Modules.pullbackComp f₂ f₁).inv.app ((Scheme.Modules.pullback π).obj D.obj) ≫
        (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullback f₁).map
          (schemeQuasicoherentDegreeOneQuotient D)) ≫
        eqToHom (by rfl) ≫
        (Scheme.Modules.pullback f₂).map φ₁.hom.hom ≫
        φ₂.hom.hom =
      (Scheme.Modules.pullback π'').map e₁₂.hom ≫ schemeQuasicoherentDegreeOneQuotient D'' := by
      rw [← hgoal_eq]
      exact hL
    rw [hgoal_eq2]
    erw [Category.id_comp]
    exact hL2
  exact hL'


end HodgeAtoms.Stack
