module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Transport of the projective-bundle map induced by an epimorphism
`φ : (pullback (𝟙 T)).obj F ⟶ G` along the canonical isomorphisms
`P(F) ≅ Proj(Sym F)` and `P(G) ≅ Proj(Sym G)`: it becomes TauCeti's `mapOfEpi` of the
corresponding map `F ⟶ G`, i.e. the relative-`Proj` map of the induced symmetric-algebra map. -/
@[blueprint "projectiveBundleMap_relativeProjMap_transport"]
theorem projectiveBundleMap_relativeProjMap_transport {T : Scheme.{u}}
    (F G : QuasicoherentSheaf T)
    (φ : (Scheme.Modules.pullback (𝟙 T)).obj F.obj ⟶ G.obj) [Epi φ] :
    (projectiveBundleIsoRelativeProj G).hom ≫
        @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi T F G
          ((Scheme.Modules.pullbackId T).inv.app F.obj ≫ φ)
          (by
            have h1 : Epi ((Scheme.Modules.pullbackId T).inv.app F.obj) :=
              @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackId T).app F.obj))
            exact epi_comp' h1 ‹Epi φ›) =
      @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) F.obj G.obj F.property G.property
          φ inferInstance ≫
        (projectiveBundleIsoRelativeProj F).hom := by
  have hψepi : Epi ((Scheme.Modules.pullbackId T).inv.app F.obj ≫ φ) := by
    have h1 : Epi ((Scheme.Modules.pullbackId T).inv.app F.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackId T).app F.obj))
    exact epi_comp' h1 ‹Epi φ›
  apply colimit.hom_ext
  intro V
  obtain ⟨Vo, hVo⟩ := V
  have hVU : Vo ≤ (𝟙 T) ⁻¹ᵁ Vo := by
    simp
  obtain ⟨m, hm, hs, hchart⟩ :=
    Scheme.Modules.projectiveBundleMap_chart (𝟙 T) F.obj G.obj φ ⟨Vo, hVo⟩ ⟨Vo, hVo⟩ hVU
  have hiso : ∀ (D : QuasicoherentSheaf T) (W : T.directedAffineCover.I₀),
      colimit.ι (projectiveBundleGluingData (D.obj : T.Modules)).functor W ≫
          (projectiveBundleIsoRelativeProj D).hom =
        projectiveBundleChartToRelProj D W ≫
          colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor
            ⟨W.1, W.2⟩ := by
    intro D W
    exact colimit.ι_desc _ _
  have hstep :
      colimit.ι ((gradedSymmetricAlgebra T).obj G).obj.relativeProjGluingData.functor
          ⟨Vo, hVo⟩ ≫
        @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi _ F G
          ((Scheme.Modules.pullbackId T).inv.app F.obj ≫ φ) hψepi =
      Proj.map (CommMon.gradedSectionsGradedHom
          ((gradedSymmetricAlgebra T).map (ObjectProperty.homMk
            ((Scheme.Modules.pullbackId T).inv.app F.obj ≫ φ))).hom Vo)
          (@TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.irrelevant_le_map_of_epi
            _ F G _ hψepi Vo hVo) ≫
        colimit.ι ((gradedSymmetricAlgebra T).obj F).obj.relativeProjGluingData.functor
          ⟨Vo, hVo⟩ := by
    refine (congrArg
      (colimit.ι ((gradedSymmetricAlgebra T).obj G).obj.relativeProjGluingData.functor
        ⟨Vo, hVo⟩ ≫ ·)
      (@TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi_def
        _ F G _ hψepi)).trans ?_
    exact CommMon.ι_relativeProjMap
      ((gradedSymmetricAlgebra T).map (ObjectProperty.homMk
        ((Scheme.Modules.pullbackId T).inv.app F.obj ≫ φ))).hom
      (@TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.irrelevant_le_map_of_epi
        _ F G _ hψepi) ⟨Vo, hVo⟩
  refine (colimit.ι_desc_assoc (F := (projectiveBundleGluingData G.obj).functor) _
    (⟨Vo, hVo⟩ : T.directedAffineCover.I₀) _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (projectiveBundleChartToRelProj G ⟨Vo, hVo⟩ ≫ ·) hstep).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ (projectiveBundleIsoRelativeProj F).hom) hchart).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg _ (hiso F ⟨Vo, hVo⟩)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  congr 1
  refine (Proj.map_comp _ _ _ _).symm.trans ?_
  refine (Proj.map_congr ?_ _ _).trans (Proj.map_comp _ _ _ _)
  have hSymmG : ∀ x, symmetricAlgebraSectionsGradedHomInv G Vo hVo x =
      (gradedSymmetricAlgebraSectionsEquiv G hVo).symm x := fun _ => rfl
  have hSymmF : ∀ x, symmetricAlgebraSectionsGradedHomInv F Vo hVo x =
      (gradedSymmetricAlgebraSectionsEquiv F hVo).symm x := fun _ => rfl
  apply GradedRingHom.ext
  intro a
  refine (GradedRingHom.comp_apply _ _ _).trans ?_
  refine (hSymmG _).trans ?_
  refine Eq.trans ?_ (GradedRingHom.comp_apply _ _ _).symm
  refine Eq.trans ?_ (congrArg _ (hSymmF a)).symm
  refine (AlgEquiv.symm_apply_eq (gradedSymmetricAlgebraSectionsEquiv G hVo)).mpr ?_
  rw [CommMon.gradedSectionsGradedHom_apply]
  nth_rewrite 1 [← AlgEquiv.apply_symm_apply (gradedSymmetricAlgebraSectionsEquiv F hVo) a]
  refine (gradedSymmetricAlgebraSectionsEquiv_naturality F
    (ObjectProperty.homMk ((Scheme.Modules.pullbackId T).inv.app F.obj ≫ φ)) hVo _).trans ?_
  congr 1
  have hop : (homOfLE hVU).op = 𝟙 (op Vo) := Subsingleton.elim _ _
  have hσ : ∀ r : Γ(T, Vo),
      (((T.presheaf.map (homOfLE hVU).op).hom.comp
        (AlgebraicGeometry.Scheme.Hom.app (𝟙 T) ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens)).hom)) r = r := by
    intro r
    rw [hop]
    simp only [RingHom.comp_apply, AlgebraicGeometry.Scheme.Hom.id_app]
    exact CategoryTheory.Functor.map_id_apply _ _ _
  have hinv : ∀ s, ((Scheme.Modules.pullbackId T).inv.app F.obj).app Vo s =
        Scheme.Hom.pullbackSections (𝟙 T) F.obj Vo s := by
    intro s
    have h := Scheme.Hom.pullbackSections_id F.obj Vo s
    refine Eq.trans (congrArg _ h.symm) ?_
    refine Eq.trans (ConcreteCategory.comp_apply _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => t (Scheme.Hom.pullbackSections (𝟙 T) F.obj Vo s))
      (AlgebraicGeometry.Scheme.Modules.Hom.comp_app
        ((Scheme.Modules.pullbackId T).hom.app F.obj)
        ((Scheme.Modules.pullbackId T).inv.app F.obj))).symm ?_
    exact (congrArg (fun t => Scheme.Modules.Hom.app t ((𝟙 T) ⁻¹ᵁ Vo)
      (Scheme.Hom.pullbackSections (𝟙 T) F.obj Vo s)) (Iso.hom_inv_id_app _ _)).trans (by rfl)
  have hmψ : ∀ s, m s =
      ((Scheme.Modules.pullbackId T).inv.app F.obj ≫ φ).app Vo s := by
    intro s
    refine (hm s).trans ?_
    refine (congrArg _ (Scheme.Hom.pullbackSectionsLE_apply (𝟙 T) F.obj _ _ hVU s)).trans ?_
    refine (congrArg _ (congrArg (fun k =>
      ((Scheme.Modules.pullback (𝟙 T)).obj F.obj).presheaf.map k
        (Scheme.Hom.pullbackSections (𝟙 T) F.obj ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens) s))
      hop)).trans ?_
    refine (congrArg _ (CategoryTheory.Functor.map_id_apply _ _ _ :
      ConcreteCategory.hom (((Scheme.Modules.pullback (𝟙 T)).obj F.obj).presheaf.map (𝟙 (op Vo)))
        (Scheme.Hom.pullbackSections (𝟙 T) F.obj ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens) s) =
      Scheme.Hom.pullbackSections (𝟙 T) F.obj ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens) s)).trans ?_
    refine (congrArg _ (hinv s).symm).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => t s)
      (AlgebraicGeometry.Scheme.Modules.Hom.comp_app _ _)).symm
    exact (ConcreteCategory.comp_apply _ _ _).symm
  have hμ : ∀ s,
      ((Scheme.Modules.sectionsFunctor Vo).map (ObjectProperty.homMk
        ((Scheme.Modules.pullbackId T).inv.app F.obj ≫ φ)).hom).hom s = m s := by
    intro s
    rw [hmψ s]
    rfl
  letI : Module Γ(T, ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens))
      Γ(F.obj, ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens)) := ModuleCat.isModule _
  letI : Module Γ(T, ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens))
      Γ(G.obj, ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens)) := ModuleCat.isModule _
  set σcomp := ((T.presheaf.map (homOfLE hVU).op).hom.comp
    (AlgebraicGeometry.Scheme.Hom.app (𝟙 T) ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens)).hom) with hσcomp
  generalize (gradedSymmetricAlgebraSectionsEquiv F hVo).symm a = b
  change SymmetricAlgebra.map Γ(T, Vo) _ b =
    SymmetricAlgebra.hironakaGradedMap σcomp _ b
  induction b using SymmetricAlgebra.induction with
  | algebraMap r =>
      letI : Algebra Γ(T, ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens))
          (SymmetricAlgebra Γ(T, ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens))
          Γ(G.obj, ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens))) :=
        _root_.SymmetricAlgebra.algebraOfRingHom σcomp
      change _ = @SymmetricAlgebra.lift _ _ _ _ _ _ _
        (_root_.SymmetricAlgebra.algebraOfRingHom σcomp)
        (SymmetricAlgebra.ιₛₗ σcomp _) ((algebraMap _ _) r)
      rw [AlgHom.commutes,
        @AlgHom.commutes _ _ _ _ _ _ _ (_root_.SymmetricAlgebra.algebraOfRingHom σcomp) _ r]
      exact congrArg _ (hσ r).symm
  | ι x =>
      letI : Algebra Γ(T, ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens))
          (SymmetricAlgebra Γ(T, ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens))
          Γ(G.obj, ((⟨Vo, hVo⟩ : T.affineOpens) : T.Opens))) :=
        _root_.SymmetricAlgebra.algebraOfRingHom σcomp
      change _ = @SymmetricAlgebra.lift _ _ _ _ _ _ _
        (_root_.SymmetricAlgebra.algebraOfRingHom σcomp)
        (SymmetricAlgebra.ιₛₗ σcomp _) ((SymmetricAlgebra.ι _ _) x)
      rw [@SymmetricAlgebra.lift_ι_apply _ _ _ _ _ _ _
        (_root_.SymmetricAlgebra.algebraOfRingHom σcomp) _ x]
      refine Eq.trans ?_ (congrArg (⇑(SymmetricAlgebra.ι Γ(T, Vo) _)) (hμ x))
      rw [SymmetricAlgebra.map_apply_ι]
      rfl
  | mul x y hx hy =>
      refine Eq.trans (map_mul _ _ _) ?_
      refine Eq.trans (congrArg₂ (· * ·) hx hy) ?_
      exact (map_mul _ _ _).symm
  | add x y hx hy =>
      refine Eq.trans (map_add _ _ _) ?_
      refine Eq.trans (congrArg₂ (· + ·) hx hy) ?_
      exact (map_add _ _ _).symm

end HodgeAtoms.Stack
