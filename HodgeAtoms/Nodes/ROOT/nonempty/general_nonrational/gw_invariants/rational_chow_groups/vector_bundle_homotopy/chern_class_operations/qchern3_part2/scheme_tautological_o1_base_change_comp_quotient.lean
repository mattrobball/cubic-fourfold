module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_o1_base_change_spec

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Compatibility of the canonical degree-one quotient maps under the composite of the
two one-step tautological O(1) base-change isomorphisms. -/

theorem schemeTautologicalO1BaseChange_comp_quotient
    {T'' T' T : Scheme.{u}} (h : T'' ⟶ T') (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T') (D'' : QuasicoherentSheaf T'')
    (e₁ : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj)
    (e₂ : (Scheme.Modules.pullback h).obj D'.obj ≅ D''.obj) :
    let e₁₂ : (Scheme.Modules.pullback (h ≫ g)).obj D.obj ≅ D''.obj :=
      (Scheme.Modules.pullbackComp h g).symm.app D.obj ≪≫
        (Scheme.Modules.pullback h).mapIso e₁ ≪≫ e₂
    let f₁ := @Scheme.Modules.projectiveBundleMap.{u} T T' g
      D.obj D'.obj D.property D'.property e₁.hom
      (@IsIso.epi_of_iso _ _ _ _ e₁.hom (Iso.isIso_hom e₁))
    let f₂ := @Scheme.Modules.projectiveBundleMap.{u} T' T'' h
      D'.obj D''.obj D'.property D''.property e₂.hom
      (@IsIso.epi_of_iso _ _ _ _ e₂.hom (Iso.isIso_hom e₂))
    let f₁₂ := @Scheme.Modules.projectiveBundleMap.{u} T T'' (h ≫ g)
      D.obj D''.obj D.property D''.property e₁₂.hom
      (@IsIso.epi_of_iso _ _ _ _ e₁₂.hom (Iso.isIso_hom e₁₂))
    let π : Scheme.Modules.projectiveBundle (D.obj : T.Modules) ⟶ T :=
        Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
      let π' : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶ T' :=
        Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
      let π'' : Scheme.Modules.projectiveBundle (D''.obj : T''.Modules) ⟶ T'' :=
        Scheme.Modules.projectiveBundleπ (D''.obj : T''.Modules)
      let hf : f₂ ≫ f₁ = f₁₂ := by
        have he₁ : Epi e₁.hom := @IsIso.epi_of_iso _ _ _ _ e₁.hom (Iso.isIso_hom e₁)
        have he₂ : Epi e₂.hom := @IsIso.epi_of_iso _ _ _ _ e₂.hom (Iso.isIso_hom e₂)
        have he₁₂ : Epi e₁₂.hom := @IsIso.epi_of_iso _ _ _ _ e₁₂.hom (Iso.isIso_hom e₁₂)
        exact @projectiveBundleMap_comp_pullback_universe T T' T'' h g D.obj D'.obj D''.obj
          D.property D'.property D''.property e₁.hom e₂.hom he₁ he₂ he₁₂
      let hsq₁ : f₁ ≫ π = π' ≫ g :=
        (projectiveBundleMap_ofIso_isPullback g D.obj D'.obj e₁).w
      let hsq₂ : f₂ ≫ π' = π'' ≫ h :=
        (projectiveBundleMap_ofIso_isPullback h D'.obj D''.obj e₂).w
      let hsq₁₂ : f₁₂ ≫ π = π'' ≫ (h ≫ g) :=
        (projectiveBundleMap_ofIso_isPullback (h ≫ g) D.obj D''.obj e₁₂).w
    let φ₁ := schemeTautologicalO1BaseChange g D D' e₁
    let φ₂ := schemeTautologicalO1BaseChange h D' D'' e₂
    (Scheme.Modules.pullbackComp π'' (h ≫ g)).hom.app D.obj ≫
            (Scheme.Modules.pullbackCongr hsq₁₂.symm).hom.app D.obj ≫
            (Scheme.Modules.pullbackComp f₁₂ π).inv.app D.obj ≫
            (Scheme.Modules.pullbackCongr hf.symm).hom.app ((Scheme.Modules.pullback π).obj D.obj) ≫
            (Scheme.Modules.pullbackComp f₂ f₁).inv.app ((Scheme.Modules.pullback π).obj D.obj) ≫
            (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullback f₁).map
              (schemeQuasicoherentDegreeOneQuotient D)) ≫
            (Scheme.Modules.pullback f₂).map
              (eqToHom (InvertibleSheaf.pullback_obj_obj f₁ (schemeTautologicalO1 D)).symm) ≫
            (Scheme.Modules.pullback f₂).map φ₁.hom.hom ≫
            φ₂.hom.hom =
          (Scheme.Modules.pullback π'').map e₁₂.hom ≫ schemeQuasicoherentDegreeOneQuotient D'' := by
  intro e₁₂ f₁ f₂ f₁₂ π π' π'' hf hsq₁ hsq₂ hsq₁₂ φ₁ φ₂
  have hφ₁ := schemeTautologicalO1BaseChange_spec g D D' e₁
  have hφ₂ := schemeTautologicalO1BaseChange_spec h D' D'' e₂
  have hprism := schemeModules_pullbackPrism f₂ f₁ f₁₂ π π' π'' h g hf hsq₁ hsq₂ hsq₁₂ D.obj
  simp only [← Category.assoc] at hprism ⊢
  rw [hprism]
  simp only [Category.assoc]
  have hstep1 : (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackComp π' g).hom.app D.obj) ≫
        (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackCongr hsq₁.symm).hom.app D.obj) ≫
        (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackComp f₁ π).inv.app D.obj) ≫
        (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullback f₁).map
          (schemeQuasicoherentDegreeOneQuotient D)) ≫
        (Scheme.Modules.pullback f₂).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj f₁ (schemeTautologicalO1 D)).symm) ≫
        (Scheme.Modules.pullback f₂).map φ₁.hom.hom =
      (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullback π').map e₁.hom) ≫
        (Scheme.Modules.pullback f₂).map (schemeQuasicoherentDegreeOneQuotient D') := by
    simp only [← Functor.map_comp]
    exact congrArg (Scheme.Modules.pullback f₂).map hφ₁
  have hstep1' := congrArg (· ≫ φ₂.hom.hom) hstep1
  rw [show (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackComp π' g).hom.app D.obj) ≫
        (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackCongr hsq₁.symm).hom.app D.obj) ≫
        (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackComp f₁ π).inv.app D.obj) ≫
        (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullback f₁).map
          (schemeQuasicoherentDegreeOneQuotient D)) ≫
        (Scheme.Modules.pullback f₂).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj f₁ (schemeTautologicalO1 D)).symm) ≫
        (Scheme.Modules.pullback f₂).map φ₁.hom.hom ≫ φ₂.hom.hom =
      (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullback π').map e₁.hom) ≫
        (Scheme.Modules.pullback f₂).map (schemeQuasicoherentDegreeOneQuotient D') ≫
        φ₂.hom.hom by
    exact hstep1'.trans (Category.assoc _ _ _)]
  have hnat1 := (Scheme.Modules.pullbackComp f₂ π').inv.naturality e₁.hom
  have hnat2 := (Scheme.Modules.pullbackCongr hsq₂.symm).hom.naturality e₁.hom
  have hnat3 := (Scheme.Modules.pullbackComp π'' h).hom.naturality e₁.hom
  have hslide :
      (Scheme.Modules.pullbackComp π'' h).hom.app ((Scheme.Modules.pullback g).obj D.obj) ≫
      (Scheme.Modules.pullbackCongr hsq₂.symm).hom.app ((Scheme.Modules.pullback g).obj D.obj) ≫
      (Scheme.Modules.pullbackComp f₂ π').inv.app ((Scheme.Modules.pullback g).obj D.obj) ≫
      (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullback π').map e₁.hom) =
      (Scheme.Modules.pullback π'').map ((Scheme.Modules.pullback h).map e₁.hom) ≫
      (Scheme.Modules.pullbackComp π'' h).hom.app D'.obj ≫
      (Scheme.Modules.pullbackCongr hsq₂.symm).hom.app D'.obj ≫
      (Scheme.Modules.pullbackComp f₂ π').inv.app D'.obj := by
    have s1 := congrArg (fun m => (Scheme.Modules.pullbackComp π'' h).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hsq₂.symm).hom.app _ ≫ m) hnat1.symm
    have s2 := congrArg (fun m => (Scheme.Modules.pullbackComp π'' h).hom.app _ ≫
        m ≫ (Scheme.Modules.pullbackComp f₂ π').inv.app D'.obj) hnat2.symm
    have s3 := congrArg (fun m => m ≫
        (Scheme.Modules.pullbackCongr hsq₂.symm).hom.app D'.obj ≫
        (Scheme.Modules.pullbackComp f₂ π').inv.app D'.obj) hnat3.symm
    simp only [Category.assoc] at s1 s2 s3
    exact s1.trans (s2.trans s3)
  have hslide' := congrArg (fun m => (Scheme.Modules.pullback π'').map
      ((Scheme.Modules.pullbackComp h g).inv.app D.obj) ≫ m ≫
      (Scheme.Modules.pullback f₂).map (schemeQuasicoherentDegreeOneQuotient D') ≫ φ₂.hom.hom)
      hslide
  simp only [Category.assoc] at hslide' ⊢
  rw [hslide']
  have hφ₂' : (Scheme.Modules.pullbackComp π'' h).hom.app D'.obj ≫
        (Scheme.Modules.pullbackCongr hsq₂.symm).hom.app D'.obj ≫
        (Scheme.Modules.pullbackComp f₂ π').inv.app D'.obj ≫
        (Scheme.Modules.pullback f₂).map (schemeQuasicoherentDegreeOneQuotient D') ≫
        φ₂.hom.hom =
      (Scheme.Modules.pullback π'').map e₂.hom ≫ schemeQuasicoherentDegreeOneQuotient D'' := by
    have ht := hφ₂
    simp only [Category.assoc, eqToHom_refl, Category.id_comp] at ht
    exact ht
  rw [hφ₂']
  rw [show e₁₂.hom = (Scheme.Modules.pullbackComp h g).inv.app D.obj ≫
      (Scheme.Modules.pullback h).map e₁.hom ≫ e₂.hom from rfl]
  have hm1 := ((Scheme.Modules.pullback π'').map_comp
    ((Scheme.Modules.pullbackComp h g).inv.app D.obj)
    ((Scheme.Modules.pullback h).map e₁.hom)).symm
  have hm2 := ((Scheme.Modules.pullback π'').map_comp
    ((Scheme.Modules.pullbackComp h g).inv.app D.obj ≫ (Scheme.Modules.pullback h).map e₁.hom)
    e₂.hom).symm
  have hm3 : ((Scheme.Modules.pullback π'').map ((Scheme.Modules.pullbackComp h g).inv.app D.obj) ≫
        (Scheme.Modules.pullback π'').map ((Scheme.Modules.pullback h).map e₁.hom)) ≫
        (Scheme.Modules.pullback π'').map e₂.hom =
      (Scheme.Modules.pullback π'').map
        ((Scheme.Modules.pullbackComp h g).inv.app D.obj ≫ (Scheme.Modules.pullback h).map e₁.hom ≫ e₂.hom) :=
    (congrArg (· ≫ _) hm1).trans (hm2.trans (congrArg _ (Category.assoc _ _ _)))
  have hm4 := congrArg (· ≫ schemeQuasicoherentDegreeOneQuotient D'') hm3
  rw [Category.assoc, Category.assoc] at hm4
  exact hm4

end HodgeAtoms.Stack
