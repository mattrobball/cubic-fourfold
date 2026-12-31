module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.Modules.IdealSheaf
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.ordinary_conormal_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data.line_comparison

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

/-- Auxiliary form of `deformationExceptionalComparison`, stated with the exceptional
projection spelled out: for a regular centre `J` in a scheme `Y`, an isomorphism `c` of its
subscheme with a scheme `B`, quasi-coherent modules `J.toModules` on `Y` and `F` on `B`, and
an isomorphism `α` of the pullback of `J.toModules` along `c.inv` followed by the centre
inclusion with `F`, the exceptional divisor is isomorphic over `B` to the projective bundle
of `F`, compatibly with the closed immersion into the projectivised centre module along the
projective-bundle map of `α`; moreover the exceptional divisor is effective Cartier, the
pulled-back `F` maps epimorphically to its restricted invertible ideal, and on every affine
chart of `B` this restricted ideal is the degree-one twisting sheaf with the pulled-back
sections sent to the degree-one generators. -/
theorem deformationExceptionalComparisonAux
    {Y B : Scheme} (J : Y.IdealSheafData) (F : B.Modules)
    [hJ : J.toModules.IsQuasicoherent] [hF : F.IsQuasicoherent]
    (hregJ : IsRegularClosedImmersion J.subschemeι)
    (c : J.subscheme ≅ B)
    (α : (Scheme.Modules.pullback (c.inv ≫ J.subschemeι)).obj J.toModules ≅ F) :
    ∃ (e : J.exceptionalDivisor.subscheme ≅ @Scheme.Modules.projectiveBundle _ F hF)
      (_ : e.hom ≫ @Scheme.Modules.projectiveBundleπ _ F hF =
        ((J.comapIso J.blowUpπ).hom ≫ pullback.snd J.blowUpπ J.subschemeι) ≫ c.hom)
      (_ : e.hom ≫ Scheme.Modules.projectiveBundleMap (c.inv ≫ J.subschemeι)
          J.toModules F α.hom =
        J.exceptionalDivisor.subschemeι ≫ J.blowUpToProjectiveBundle)
      (hC : J.exceptionalDivisor.IsEffectiveCartier)
      (q : (Scheme.Modules.pullback
          (((J.comapIso J.blowUpπ).hom ≫ pullback.snd J.blowUpπ J.subschemeι) ≫
            c.hom)).obj F ⟶
        ((InvertibleSheaf.pullback J.exceptionalDivisor.subschemeι).obj
          hC.toInvertibleSheaf).obj),
      Epi q ∧
      let E := J.exceptionalDivisor
      let L := ((InvertibleSheaf.pullback E.subschemeι).obj hC.toInvertibleSheaf).obj
      let πD : E.subscheme ⟶ B :=
        ((J.comapIso J.blowUpπ).hom ≫ pullback.snd J.blowUpπ J.subschemeι) ≫ c.hom
      letI := hF
      ∀ U : B.affineOpens,
        let f := colimit.ι (projectiveBundleGluingData F).functor U ≫ e.inv
        ∃ (h : ⊤ ≤ f ⁻¹ᵁ (πD ⁻¹ᵁ U.1))
          (eU : (Scheme.Modules.pullback f).obj L ≅
            Proj.twistingSheaf (SymmetricAlgebra.grading Γ(B, U) Γ(F, U)) 1),
          ∀ m : Γ(F, U),
            eU.hom.app ⊤ (f.pullbackSectionsLE L (πD ⁻¹ᵁ U.1) ⊤ h
              (q.app (πD ⁻¹ᵁ U.1) (πD.pullbackSections F U.1 m))) =
                Proj.toTwistingSheaf _ (j := 1) rfl ⊤
                  ⟨SymmetricAlgebra.ι Γ(B, U) Γ(F, U) m, by
                    simp [SymmetricAlgebra.grading]⟩ := by
  classical
  -- The cartesian square of projective bundles over `B ⟶ Y` from `α`.
  have hs := HodgeAtoms.Stack.projectiveBundleMap_ofIso_isPullback (c.inv ≫ J.subschemeι)
    J.toModules F α
  let Fα : @Scheme.Modules.projectiveBundle _ F hF ⟶ J.toModules.projectiveBundle :=
    Scheme.Modules.projectiveBundleMap (c.inv ≫ J.subschemeι) J.toModules F α.hom
  -- The exceptional divisor is the restriction of `ℙ(J.toModules)` to the centre.
  have hI : ∀ U : Y.affineOpens, ConormalComparisonIso (J.ideal U) :=
    fun U => ordinaryConormalComparison (Over.mk (𝟙 Y)) J hregJ U
  let m : pullback J.blowUpπ J.subschemeι ⟶
      pullback J.toModules.projectiveBundleπ J.subschemeι :=
    pullback.map J.blowUpπ J.subschemeι J.toModules.projectiveBundleπ J.subschemeι
      J.blowUpToProjectiveBundle (𝟙 _) (𝟙 _)
      (by rw [Scheme.IdealSheafData.blowUpToProjectiveBundle_π, Category.comp_id])
      (by rw [Category.comp_id, Category.id_comp])
  haveI : IsIso m := exceptional_bundle_comparison J hI
  have hm_fst : m ≫ pullback.fst J.toModules.projectiveBundleπ J.subschemeι =
      pullback.fst J.blowUpπ J.subschemeι ≫ J.blowUpToProjectiveBundle := by
    simp [m]
  have hm_snd : m ≫ pullback.snd J.toModules.projectiveBundleπ J.subschemeι =
      pullback.snd J.blowUpπ J.subschemeι := by
    simp [m]
  -- Reindexing the projective bundle over `c.inv ≫ ι` to one over `ι`, along `c`.
  let θ : pullback J.toModules.projectiveBundleπ (c.inv ≫ J.subschemeι) ≅
      pullback J.toModules.projectiveBundleπ J.subschemeι :=
    { hom := pullback.lift
        (pullback.fst J.toModules.projectiveBundleπ (c.inv ≫ J.subschemeι))
        (pullback.snd J.toModules.projectiveBundleπ (c.inv ≫ J.subschemeι) ≫ c.inv)
        (by rw [pullback.condition, ← Category.assoc])
      inv := pullback.lift (pullback.fst J.toModules.projectiveBundleπ J.subschemeι)
        (pullback.snd J.toModules.projectiveBundleπ J.subschemeι ≫ c.hom)
        (by
          rw [pullback.condition, Category.assoc _ c.hom (c.inv ≫ J.subschemeι),
            ← Category.assoc c.hom c.inv J.subschemeι, Iso.hom_inv_id, Category.id_comp])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have hθ_hom_fst : θ.hom ≫ pullback.fst J.toModules.projectiveBundleπ J.subschemeι =
      pullback.fst J.toModules.projectiveBundleπ (c.inv ≫ J.subschemeι) :=
    pullback.lift_fst _ _ _
  have hθ_hom_snd : θ.hom ≫ pullback.snd J.toModules.projectiveBundleπ J.subschemeι =
      pullback.snd J.toModules.projectiveBundleπ (c.inv ≫ J.subschemeι) ≫ c.inv :=
    pullback.lift_snd _ _ _
  have hθ_inv_fst : θ.inv ≫ pullback.fst J.toModules.projectiveBundleπ
        (c.inv ≫ J.subschemeι) =
      pullback.fst J.toModules.projectiveBundleπ J.subschemeι := by
    calc θ.inv ≫ pullback.fst J.toModules.projectiveBundleπ (c.inv ≫ J.subschemeι)
        = θ.inv ≫ (θ.hom ≫ pullback.fst J.toModules.projectiveBundleπ J.subschemeι) :=
          congrArg (θ.inv ≫ ·) hθ_hom_fst.symm
      _ = pullback.fst J.toModules.projectiveBundleπ J.subschemeι := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hθ_inv_snd : θ.inv ≫ pullback.snd J.toModules.projectiveBundleπ
        (c.inv ≫ J.subschemeι) =
      pullback.snd J.toModules.projectiveBundleπ J.subschemeι ≫ c.hom := by
    have hs1 : pullback.snd J.toModules.projectiveBundleπ (c.inv ≫ J.subschemeι) =
        θ.hom ≫ pullback.snd J.toModules.projectiveBundleπ J.subschemeι ≫ c.hom := by
      rw [← Category.assoc, hθ_hom_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    calc θ.inv ≫ pullback.snd J.toModules.projectiveBundleπ (c.inv ≫ J.subschemeι)
        = θ.inv ≫ (θ.hom ≫ pullback.snd J.toModules.projectiveBundleπ J.subschemeι ≫
            c.hom) :=
          congrArg (θ.inv ≫ ·) hs1
      _ = pullback.snd J.toModules.projectiveBundleπ J.subschemeι ≫ c.hom := by
          rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let e : J.exceptionalDivisor.subscheme ≅ @Scheme.Modules.projectiveBundle _ F hF :=
    (J.comapIso J.blowUpπ) ≪≫ asIso m ≪≫ θ.symm ≪≫ hs.isoPullback.symm
  let πD : J.exceptionalDivisor.subscheme ⟶ B :=
    ((J.comapIso J.blowUpπ).hom ≫ pullback.snd J.blowUpπ J.subschemeι) ≫ c.hom
  have he : e.hom ≫ @Scheme.Modules.projectiveBundleπ _ F hF = πD := by
    have h1 : hs.isoPullback.inv ≫ @Scheme.Modules.projectiveBundleπ _ F hF =
        pullback.snd J.toModules.projectiveBundleπ (c.inv ≫ J.subschemeι) :=
      IsPullback.isoPullback_inv_snd hs
    have h2 : m ≫ θ.inv ≫ hs.isoPullback.inv ≫ @Scheme.Modules.projectiveBundleπ _ F hF =
        pullback.snd J.blowUpπ J.subschemeι ≫ c.hom := by
      rw [h1, hθ_inv_snd, ← Category.assoc, hm_snd]
    have h3 : e.hom ≫ @Scheme.Modules.projectiveBundleπ _ F hF =
        (J.comapIso J.blowUpπ).hom ≫
          (m ≫ θ.inv ≫ hs.isoPullback.inv ≫ @Scheme.Modules.projectiveBundleπ _ F hF) := by
      show (((J.comapIso J.blowUpπ).hom ≫ m ≫ θ.inv ≫ hs.isoPullback.inv) ≫
        @Scheme.Modules.projectiveBundleπ _ F hF) = _
      simp only [Category.assoc]
    refine h3.trans ?_
    rw [h2, ← Category.assoc]
    rfl
  have heMap : e.hom ≫ Fα =
      J.exceptionalDivisor.subschemeι ≫ J.blowUpToProjectiveBundle := by
    have h1 : hs.isoPullback.inv ≫ Fα =
        pullback.fst J.toModules.projectiveBundleπ (c.inv ≫ J.subschemeι) :=
      IsPullback.isoPullback_inv_fst hs
    have h2 : m ≫ θ.inv ≫ hs.isoPullback.inv ≫ Fα =
        pullback.fst J.blowUpπ J.subschemeι ≫ J.blowUpToProjectiveBundle := by
      rw [h1, hθ_inv_fst, hm_fst]
    have h3 : e.hom ≫ Fα = (J.comapIso J.blowUpπ).hom ≫
        (m ≫ θ.inv ≫ hs.isoPullback.inv ≫ Fα) := by
      show (((J.comapIso J.blowUpπ).hom ≫ m ≫ θ.inv ≫ hs.isoPullback.inv) ≫ Fα) = _
      simp only [Category.assoc]
    refine h3.trans ?_
    rw [h2, ← Category.assoc]
    exact congrArg (· ≫ J.blowUpToProjectiveBundle)
      (Scheme.IdealSheafData.comapIso_hom_fst J J.blowUpπ)
  have hC : J.exceptionalDivisor.IsEffectiveCartier :=
    blowupExceptionalDivisor_isEffectiveCartier J
  -- The exceptional ideal is the pullback of `𝒪_{ℙ(J.toModules)}(1)`.
  obtain ⟨β⟩ := HodgeAtoms.blowUpExceptionalIdealIsoTautologicalO1 J hC
  let D0 : QuasicoherentSheaf B := ⟨F, hF⟩
  let DI : QuasicoherentSheaf Y := ⟨J.toModules, hJ⟩
  let O1 := HodgeAtoms.Stack.schemeTautologicalO1 D0
  let OI := HodgeAtoms.Stack.schemeTautologicalO1 DI
  let κ := HodgeAtoms.Stack.schemeTautologicalO1BaseChange (c.inv ≫ J.subschemeι) DI D0 α
  let κM : (Scheme.Modules.pullback Fα).obj OI.obj ≅ O1.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj Fα OI).symm ≪≫ (ObjectProperty.ι _).mapIso κ
  let ιE := J.exceptionalDivisor.subschemeι
  let b := J.blowUpToProjectiveBundle
  let L := ((InvertibleSheaf.pullback ιE).obj hC.toInvertibleSheaf).obj
  have hL : L = (Scheme.Modules.pullback ιE).obj (J.comap J.blowUpπ).sheaf := by
    simp only [L, InvertibleSheaf.pullback_obj_obj, hC.toInvertibleSheaf_obj]
    rfl
  let a : L ≅ ((InvertibleSheaf.pullback e.hom).obj O1).obj :=
    eqToIso hL ≪≫ (Scheme.Modules.pullback ιE).mapIso β ≪≫
      (Scheme.Modules.pullbackComp ιE b).app OI.obj ≪≫
      (Scheme.Modules.pullbackCongr heMap.symm).app OI.obj ≪≫
      ((Scheme.Modules.pullbackComp e.hom Fα).app OI.obj).symm ≪≫
      (Scheme.Modules.pullback e.hom).mapIso κM ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj e.hom O1).symm
  -- The canonical quotient transported by `e`.
  let qCan : (Scheme.Modules.pullback πD).obj F ⟶
      ((InvertibleSheaf.pullback e.hom).obj O1).obj :=
    (Scheme.Modules.pullbackCongr he).inv.app F ≫
      (Scheme.Modules.pullbackComp e.hom (@Scheme.Modules.projectiveBundleπ _ F hF)).inv.app F ≫
      (Scheme.Modules.pullback e.hom).map
        (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient D0) ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj e.hom O1).symm
  have hqCan : Epi qCan := by
    have : Epi (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient D0) :=
      HodgeAtoms.Stack.schemeTautologicalQuotient_epi D0
    refine epi_comp' ?_ (epi_comp' ?_ (epi_comp' ?_ ?_))
    · have : IsIso ((Scheme.Modules.pullbackCongr he).inv.app F) :=
        inferInstanceAs (IsIso (((Scheme.Modules.pullbackCongr he).app F).inv))
      infer_instance
    · have : IsIso ((Scheme.Modules.pullbackComp e.hom
          (@Scheme.Modules.projectiveBundleπ _ F hF)).inv.app F) :=
        inferInstanceAs (IsIso (((Scheme.Modules.pullbackComp e.hom
          (@Scheme.Modules.projectiveBundleπ _ F hF)).app F).inv))
      infer_instance
    · exact HodgeAtoms.Stack.schemeModulesPullback_map_epi e.hom _
    · infer_instance
  refine ⟨e, he, heMap, hC, qCan ≫ a.inv,
    epi_comp' hqCan (@IsIso.epi_of_iso _ _ _ _ a.inv (Iso.isIso_inv a)), ?_⟩
  intro E L' πD' U f
  have hfχ : f ≫ e.hom = colimit.ι (projectiveBundleGluingData F).functor U :=
    (Category.assoc _ e.inv e.hom).trans
      ((congrArg (colimit.ι (projectiveBundleGluingData F).functor U ≫ ·) e.inv_hom_id).trans
        (Category.comp_id _))
  have hfπ : f ≫ πD = colimit.ι (projectiveBundleGluingData F).functor U ≫
      @Scheme.Modules.projectiveBundleπ _ F hF :=
    (congrArg (f ≫ ·) he.symm).trans
      ((Category.assoc f e.hom (@Scheme.Modules.projectiveBundleπ _ F hF)).symm.trans
        (congrArg (· ≫ @Scheme.Modules.projectiveBundleπ _ F hF) hfχ))
  have hb : colimit.ι (projectiveBundleGluingData F).functor U ≫
        @Scheme.Modules.projectiveBundleπ _ F hF =
      (projectiveBundleGluingData F).natTrans.app U ≫ U.1.ι :=
    (projectiveBundleGluingData F).ι_toBase U
  have htop : ((projectiveBundleGluingData F).natTrans.app U ≫ U.1.ι) ⁻¹ᵁ U.1 = ⊤ :=
    (Scheme.Hom.comp_preimage _ _ _).trans
      ((congrArg (fun W => (projectiveBundleGluingData F).natTrans.app U ⁻¹ᵁ W)
        U.1.ι_preimage_self).trans (Scheme.Hom.preimage_top _))
  have h : ⊤ ≤ f ⁻¹ᵁ (πD ⁻¹ᵁ U.1) :=
    le_of_eq (htop.symm.trans ((congrArg (fun g => g ⁻¹ᵁ U.1) (hfπ.trans hb)).symm.trans
      (Scheme.Hom.comp_preimage f πD U.1)))
  obtain ⟨cU, hcU⟩ := tautologicalO1_chart_canonical D0 πD e he U h
  refine ⟨h, (Scheme.Modules.pullback f).mapIso a ≪≫ cU, fun s => ?_⟩
  have key : ((Scheme.Modules.pullback f).map a.hom).app ⊤
      (f.pullbackSectionsLE L (πD ⁻¹ᵁ U.1) ⊤ h
        ((qCan ≫ a.inv).app (πD ⁻¹ᵁ U.1) (πD.pullbackSections F U.1 s))) =
      ((Scheme.Modules.pullback f).map qCan).app ⊤
        (f.pullbackSectionsLE ((Scheme.Modules.pullback πD).obj F) (πD ⁻¹ᵁ U.1) ⊤ h
          (πD.pullbackSections F U.1 s)) := by
    rw [Scheme.Hom.pullbackSectionsLE_naturality, Scheme.Hom.pullbackSectionsLE_naturality]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Category.assoc,
      a.inv_hom_id, Category.comp_id]
  exact (congrArg (fun x => (cU.hom.app ⊤) x) key).trans (hcU s)

end HodgeAtoms
