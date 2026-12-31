module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import Hironaka.Scheme.BlowUp.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.conormalSheaf_isQuasicoherent
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.conormal_sheaf_ideal_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.ordinary_conormal_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data.line_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

/-- The exceptional divisor of the blowup of `X` along a regular closed immersion `Z` is the projectivized conormal bundle over `Z`, is effective Cartier, and its restricted ideal is the universal Serre quotient of the pulled-back conormal sheaf, chart by chart. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.ordinary_exceptional_data"]
theorem degenerationOrdinaryExceptionalData {S : Scheme} (X : Over S) (Z : X.left.IdealSheafData)
    (hRegular : IsRegularClosedImmersion Z.subschemeι) :
    ∃ (hQC : (Scheme.Hom.conormal Z.subschemeι).obj.IsQuasicoherent)
      (e : Z.exceptionalDivisor.subscheme ≅
        @Scheme.Modules.projectiveBundle _ (Scheme.Hom.conormal Z.subschemeι).obj hQC)
      (_ : e.hom ≫ @Scheme.Modules.projectiveBundleπ _ (Scheme.Hom.conormal Z.subschemeι).obj hQC =
        (masterExceptionalProj X Z).left)
      (hC : Z.exceptionalDivisor.IsEffectiveCartier)
      (q : (Scheme.Modules.pullback (masterExceptionalProj X Z).left).obj (Scheme.Hom.conormal Z.subschemeι).obj ⟶
        ((InvertibleSheaf.pullback Z.exceptionalDivisor.subschemeι).obj hC.toInvertibleSheaf).obj),
      Epi q ∧
      let E := Z.exceptionalDivisor
      let L := ((InvertibleSheaf.pullback E.subschemeι).obj hC.toInvertibleSheaf).obj
      let F : Scheme.Modules _ := (Scheme.Hom.conormal Z.subschemeι).obj
      let πD : E.subscheme ⟶ Z.subscheme := (masterExceptionalProj X Z).left
      letI := hQC
      ∀ U : Z.subscheme.affineOpens,
        let f := colimit.ι (projectiveBundleGluingData F).functor U ≫ e.inv
        ∃ (h : ⊤ ≤ f ⁻¹ᵁ (πD ⁻¹ᵁ U.1))
          (e : (Scheme.Modules.pullback f).obj L ≅
            Proj.twistingSheaf (SymmetricAlgebra.grading Γ(Z.subscheme, U) Γ(F, U)) 1),
          ∀ m : Γ(F, U),
            e.hom.app ⊤ (f.pullbackSectionsLE L (πD ⁻¹ᵁ U.1) ⊤ h
              (q.app (πD ⁻¹ᵁ U.1) (πD.pullbackSections F U.1 m))) =
                Proj.toTwistingSheaf _ (j := 1) rfl ⊤
                  ⟨SymmetricAlgebra.ι Γ(Z.subscheme, U) Γ(F, U) m, by
                    simp [SymmetricAlgebra.grading]⟩ := by
  classical
  have hQC : (Scheme.Hom.conormal Z.subschemeι).obj.IsQuasicoherent :=
    conormalSheaf_isQuasicoherent Z.subschemeι
  letI := hQC
  haveI hIqc : Z.toModules.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.left.ringCatSheaf).prop_of_iso (sheafToModulesIso Z)
      (Scheme.IdealSheafData.isQuasicoherent_sheaf Z)
  let C : Z.subscheme.Modules := (Scheme.Hom.conormal Z.subschemeι).obj
  obtain ⟨φ⟩ := conormal_sheaf_ideal_pullback Z
  let ψ : (Scheme.Modules.pullback Z.subschemeι).obj Z.toModules ≅ C := φ.symm
  -- the cartesian square of projective bundles over `Z ⟶ X`
  have hs := HodgeAtoms.Stack.projectiveBundleMap_ofIso_isPullback Z.subschemeι Z.toModules C ψ
  let Fψ : C.projectiveBundle ⟶ Z.toModules.projectiveBundle :=
    Scheme.Modules.projectiveBundleMap Z.subschemeι Z.toModules C ψ.hom
  -- the exceptional divisor is the restriction of `ℙ(I)` to `Z`
  have hI : ∀ U : X.left.affineOpens, ConormalComparisonIso (Z.ideal U) :=
    fun U => ordinaryConormalComparison X Z hRegular U
  let m : pullback Z.blowUpπ Z.subschemeι ⟶
      pullback Z.toModules.projectiveBundleπ Z.subschemeι :=
    pullback.map Z.blowUpπ Z.subschemeι Z.toModules.projectiveBundleπ Z.subschemeι
      Z.blowUpToProjectiveBundle (𝟙 _) (𝟙 _)
      (by rw [Scheme.IdealSheafData.blowUpToProjectiveBundle_π, Category.comp_id])
      (by rw [Category.comp_id, Category.id_comp])
  haveI : IsIso m := exceptional_bundle_comparison Z hI
  have hm_fst : m ≫ pullback.fst Z.toModules.projectiveBundleπ Z.subschemeι =
      pullback.fst Z.blowUpπ Z.subschemeι ≫ Z.blowUpToProjectiveBundle := by
    simp [m]
  have hm_snd : m ≫ pullback.snd Z.toModules.projectiveBundleπ Z.subschemeι =
      pullback.snd Z.blowUpπ Z.subschemeι := by
    simp [m]
  let e : Z.exceptionalDivisor.subscheme ≅ C.projectiveBundle :=
    (Z.comapIso Z.blowUpπ) ≪≫ asIso m ≪≫ hs.isoPullback.symm
  let πD : Z.exceptionalDivisor.subscheme ⟶ Z.subscheme := (masterExceptionalProj X Z).left
  have he : e.hom ≫ C.projectiveBundleπ = πD := by
    have h1 : hs.isoPullback.inv ≫ C.projectiveBundleπ =
        pullback.snd Z.toModules.projectiveBundleπ Z.subschemeι :=
      IsPullback.isoPullback_inv_snd hs
    have h2 : m ≫ hs.isoPullback.inv ≫ C.projectiveBundleπ =
        pullback.snd Z.blowUpπ Z.subschemeι := by
      rw [h1, hm_snd]
    have h3 : e.hom ≫ C.projectiveBundleπ = (Z.comapIso Z.blowUpπ).hom ≫
        (m ≫ hs.isoPullback.inv ≫ C.projectiveBundleπ) := by
      show ((Z.comapIso Z.blowUpπ).hom ≫ m ≫ hs.isoPullback.inv) ≫ C.projectiveBundleπ = _
      simp only [Category.assoc]
    exact h3.trans ((congrArg ((Z.comapIso Z.blowUpπ).hom ≫ ·) h2).trans
      (masterExceptionalProj_left X Z).symm)
  have heMap : e.hom ≫ Fψ = Z.exceptionalDivisor.subschemeι ≫ Z.blowUpToProjectiveBundle := by
    have h1 : hs.isoPullback.inv ≫ Fψ =
        pullback.fst Z.toModules.projectiveBundleπ Z.subschemeι :=
      IsPullback.isoPullback_inv_fst hs
    have h2 : m ≫ hs.isoPullback.inv ≫ Fψ =
        pullback.fst Z.blowUpπ Z.subschemeι ≫ Z.blowUpToProjectiveBundle := by
      rw [h1, hm_fst]
    have h3 : e.hom ≫ Fψ = (Z.comapIso Z.blowUpπ).hom ≫ (m ≫ hs.isoPullback.inv ≫ Fψ) := by
      show ((Z.comapIso Z.blowUpπ).hom ≫ m ≫ hs.isoPullback.inv) ≫ Fψ = _
      simp only [Category.assoc]
    exact h3.trans ((congrArg ((Z.comapIso Z.blowUpπ).hom ≫ ·) h2).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ Z.blowUpToProjectiveBundle)
          (Scheme.IdealSheafData.comapIso_hom_fst Z Z.blowUpπ))))
  have hC : Z.exceptionalDivisor.IsEffectiveCartier :=
    blowupExceptionalDivisor_isEffectiveCartier Z
  -- the exceptional ideal is the pullback of `𝒪_{ℙ(I)}(1)`
  obtain ⟨β⟩ := HodgeAtoms.blowUpExceptionalIdealIsoTautologicalO1 Z hC
  let D0 : QuasicoherentSheaf Z.subscheme := ⟨C, hQC⟩
  let DI : QuasicoherentSheaf X.left := ⟨Z.toModules, hIqc⟩
  let O1 := HodgeAtoms.Stack.schemeTautologicalO1 D0
  let OI := HodgeAtoms.Stack.schemeTautologicalO1 DI
  let κ := HodgeAtoms.Stack.schemeTautologicalO1BaseChange Z.subschemeι DI D0 ψ
  let κM : (Scheme.Modules.pullback Fψ).obj OI.obj ≅ O1.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj Fψ OI).symm ≪≫ (ObjectProperty.ι _).mapIso κ
  let ιE := Z.exceptionalDivisor.subschemeι
  let b := Z.blowUpToProjectiveBundle
  let L := ((InvertibleSheaf.pullback ιE).obj hC.toInvertibleSheaf).obj
  have hL : L = (Scheme.Modules.pullback ιE).obj (Z.comap Z.blowUpπ).sheaf := by
    simp only [L, InvertibleSheaf.pullback_obj_obj, hC.toInvertibleSheaf_obj]
    rfl
  let a : L ≅ ((InvertibleSheaf.pullback e.hom).obj O1).obj :=
    eqToIso hL ≪≫ (Scheme.Modules.pullback ιE).mapIso β ≪≫
      (Scheme.Modules.pullbackComp ιE b).app OI.obj ≪≫
      (Scheme.Modules.pullbackCongr heMap.symm).app OI.obj ≪≫
      ((Scheme.Modules.pullbackComp e.hom Fψ).app OI.obj).symm ≪≫
      (Scheme.Modules.pullback e.hom).mapIso κM ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj e.hom O1).symm
  -- the canonical quotient transported by `e`
  let qCan : (Scheme.Modules.pullback πD).obj C ⟶
      ((InvertibleSheaf.pullback e.hom).obj O1).obj :=
    (Scheme.Modules.pullbackCongr he).inv.app C ≫
      (Scheme.Modules.pullbackComp e.hom C.projectiveBundleπ).inv.app C ≫
      (Scheme.Modules.pullback e.hom).map
        (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient D0) ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj e.hom O1).symm
  have hqCan : Epi qCan := by
    have : Epi (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient D0) :=
      HodgeAtoms.Stack.schemeTautologicalQuotient_epi D0
    refine epi_comp' ?_ (epi_comp' ?_ (epi_comp' ?_ ?_))
    · have : IsIso ((Scheme.Modules.pullbackCongr he).inv.app C) :=
        inferInstanceAs (IsIso (((Scheme.Modules.pullbackCongr he).app C).inv))
      infer_instance
    · have : IsIso ((Scheme.Modules.pullbackComp e.hom C.projectiveBundleπ).inv.app C) :=
        inferInstanceAs (IsIso (((Scheme.Modules.pullbackComp e.hom C.projectiveBundleπ).app C).inv))
      infer_instance
    · exact HodgeAtoms.Stack.schemeModulesPullback_map_epi e.hom _
    · infer_instance
  refine ⟨hQC, e, he, hC, qCan ≫ a.inv, epi_comp' hqCan inferInstance, ?_⟩
  intro E L' F πD' U f
  have hfχ : f ≫ e.hom = colimit.ι (projectiveBundleGluingData C).functor U :=
    (Category.assoc _ e.inv e.hom).trans
      ((congrArg (colimit.ι (projectiveBundleGluingData C).functor U ≫ ·) e.inv_hom_id).trans
        (Category.comp_id _))
  have hfπ : f ≫ πD = colimit.ι (projectiveBundleGluingData C).functor U ≫
      C.projectiveBundleπ :=
    (congrArg (f ≫ ·) he.symm).trans ((Category.assoc f e.hom C.projectiveBundleπ).symm.trans
      (congrArg (· ≫ C.projectiveBundleπ) hfχ))
  have hb : colimit.ι (projectiveBundleGluingData C).functor U ≫ C.projectiveBundleπ =
      (projectiveBundleGluingData C).natTrans.app U ≫ U.1.ι :=
    (projectiveBundleGluingData C).ι_toBase U
  have htop : ((projectiveBundleGluingData C).natTrans.app U ≫ U.1.ι) ⁻¹ᵁ U.1 = ⊤ :=
    (Scheme.Hom.comp_preimage _ _ _).trans
      ((congrArg (fun W => (projectiveBundleGluingData C).natTrans.app U ⁻¹ᵁ W)
        U.1.ι_preimage_self).trans (Scheme.Hom.preimage_top _))
  have h : ⊤ ≤ f ⁻¹ᵁ (πD ⁻¹ᵁ U.1) :=
    le_of_eq (htop.symm.trans ((congrArg (fun g => g ⁻¹ᵁ U.1) (hfπ.trans hb)).symm.trans
      (Scheme.Hom.comp_preimage f πD U.1)))
  obtain ⟨cU, hcU⟩ := tautologicalO1_chart_canonical D0 πD e he U h
  refine ⟨h, (Scheme.Modules.pullback f).mapIso a ≪≫ cU, fun s => ?_⟩
  have key : ((Scheme.Modules.pullback f).map a.hom).app ⊤
      (f.pullbackSectionsLE L (πD ⁻¹ᵁ U.1) ⊤ h
        ((qCan ≫ a.inv).app (πD ⁻¹ᵁ U.1) (πD.pullbackSections C U.1 s))) =
      ((Scheme.Modules.pullback f).map qCan).app ⊤
        (f.pullbackSectionsLE ((Scheme.Modules.pullback πD).obj C) (πD ⁻¹ᵁ U.1) ⊤ h
          (πD.pullbackSections C U.1 s)) := by
    rw [Scheme.Hom.pullbackSectionsLE_naturality, Scheme.Hom.pullbackSectionsLE_naturality]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Category.assoc,
      a.inv_hom_id, Category.comp_id]
  exact (congrArg (fun x => (cU.hom.app ⊤) x) key).trans (hcU s)

end HodgeAtoms
