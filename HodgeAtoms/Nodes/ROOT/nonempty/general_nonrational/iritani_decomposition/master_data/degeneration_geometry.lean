module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine
import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import Mathlib.Order.SuccPred.Fin
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_canonical

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I


/-- The ordinary hyperplane quotient, transported from the universal degree-one quotient
along the exceptional projective-bundle isomorphism and the tautological comparison. -/
noncomputable def ordinaryHyperplaneQuotientOf {S : Scheme} {X : Over S}
    {I : X.left.IdealSheafData}
    (model : (Σ T : Grp (Over S), ModObj T.X Pline[S]) := standardProjectiveLineScalingAction S)
    (g : degenerationGeometry (S := S) X I model) :
    (Scheme.Modules.pullback (masterExceptionalProj X I).left).obj
        (Scheme.Hom.conormal I.subschemeι).obj ⟶
      ((InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj
        g.ordinaryCartier.toInvertibleSheaf).obj :=
  let e := g.ordinaryExceptional
  let he := g.ordinaryExceptional_over
  let D : TauCeti.AlgebraicGeometry.QuasicoherentSheaf I.subscheme :=
    ⟨(Scheme.Hom.conormal I.subschemeι).obj, g.conormalQC⟩
  ((Scheme.Modules.pullbackCongr he).inv.app (Scheme.Hom.conormal I.subschemeι).obj ≫
    (Scheme.Modules.pullbackComp e.hom
      (@Scheme.Modules.projectiveBundleπ _ (Scheme.Hom.conormal I.subschemeι).obj g.conormalQC)).inv.app
      (Scheme.Hom.conormal I.subschemeι).obj ≫
    (Scheme.Modules.pullback e.hom).map (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient D) ≫
    g.ordinaryTautologicalIso.hom.hom)

/-- The chart restriction isomorphism, applied to the pulled-back degree-one
section, gives the degree-one twisting section on the chart. -/
theorem relativeProjChartTwistingSection {T : Scheme} (A : CommMon (GradedObject ℕ T.Modules))
    (U : T.affineOpens) [∀ n, SheafOfModules.IsQuasicoherent (A.X n)] (s1 : Γ(A.X 1, U.1))
    (hrelιoi : IsOpenImmersion (A.relativeProjCover.f ⟨U.1, U.2⟩)) :
    (A.restrictRelativeProjTwistingSheafIso 1 ⟨U.1, U.2⟩).hom.app
        (A.relativeProjCover.f ⟨U.1, U.2⟩ ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.1))
        (((@Scheme.Modules.restrictFunctorIsoPullback _ _ (A.relativeProjCover.f ⟨U.1, U.2⟩) hrelιoi).inv.app
            (A.relativeProjTwistingSheaf 1)).app
          (A.relativeProjCover.f ⟨U.1, U.2⟩ ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.1))
          ((A.relativeProjCover.f ⟨U.1, U.2⟩).pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
            (A.relativeProjToBase ⁻¹ᵁ U.1)
            (A.relativeProjCover.f ⟨U.1, U.2⟩ ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.1)) le_rfl
            ((A.relativeProjToTwistingSheaf Nat.cast_one).app U.1 s1))) =
      Proj.toTwistingSheaf (A.gradedSectionsGrading U.1) rfl
        (A.relativeProjCover.f ⟨U.1, U.2⟩ ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.1))
        ⟨DirectSum.of _ 1 s1, A.of_mem_gradedSectionsGrading 1 _⟩ := by
  haveI := hrelιoi
  have h1 : (A.relativeProjCover.f ⟨U.1, U.2⟩).pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
        (A.relativeProjToBase ⁻¹ᵁ U.1)
        ((A.relativeProjCover.f ⟨U.1, U.2⟩) ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.1)) le_rfl
        ((A.relativeProjToTwistingSheaf Nat.cast_one).app U.1
          s1) =
      Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection (A.relativeProjCover.f ⟨U.1, U.2⟩) (A.relativeProjTwistingSheaf 1)
        (A.relativeProjToBase ⁻¹ᵁ U.1)
        ((A.relativeProjCover.f ⟨U.1, U.2⟩) ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.1)) le_rfl
        ((A.relativeProjToTwistingSheaf Nat.cast_one).app U.1
          s1) := by
    erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    rfl
  have hrestrict : ((@Scheme.Modules.restrictFunctorIsoPullback _ _ (A.relativeProjCover.f ⟨U.1, U.2⟩) hrelιoi).inv.app
        (A.relativeProjTwistingSheaf 1)).app
        ((A.relativeProjCover.f ⟨U.1, U.2⟩) ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.1))
        ((A.relativeProjCover.f ⟨U.1, U.2⟩).pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
          (A.relativeProjToBase ⁻¹ᵁ U.1)
          ((A.relativeProjCover.f ⟨U.1, U.2⟩) ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.1)) le_rfl
          ((A.relativeProjToTwistingSheaf Nat.cast_one).app U.1
            s1)) =
      (A.relativeProjTwistingSheaf 1).presheaf.map
        (homOfLE ((A.relativeProjCover.f ⟨U.1, U.2⟩).image_preimage_le (A.relativeProjToBase ⁻¹ᵁ U.1))).op
        ((A.relativeProjToTwistingSheaf Nat.cast_one).app U.1
          s1) := by
    rw [h1]
    exact @Stacks.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback_inv_pullbackSection
      _ _ (A.relativeProjCover.f ⟨U.1, U.2⟩) hrelιoi _ _ _ le_rfl ((A.relativeProjCover.f ⟨U.1, U.2⟩).image_preimage_le _) _
  rw [hrestrict]
  erw [CommMon.restrictRelativeProjTwistingSheafIso_hom]
  have h2 := TauCeti.ModulesGlueData.restrictGluedHom_app_apply
    (A.relativeProjTwistingSheafGlueData 1) ⟨U.1, U.2⟩
    ((A.relativeProjCover.f ⟨U.1, U.2⟩) ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.1))
    ((A.relativeProjTwistingSheaf 1).presheaf.map
      (homOfLE ((A.relativeProjCover.f ⟨U.1, U.2⟩).image_preimage_le (A.relativeProjToBase ⁻¹ᵁ U.1))).op
      ((A.relativeProjToTwistingSheaf Nat.cast_one).app U.1
        s1))
  erw [h2, Stacks.AlgebraicGeometry.Scheme.Modules.Hom.app_presheaf_map]
  have h3 : ((A.relativeProjTwistingSheafGlueData 1).π ⟨U.1, U.2⟩).app
        (A.relativeProjToBase ⁻¹ᵁ U.1)
        ((A.relativeProjToTwistingSheaf Nat.cast_one).app U.1
          s1) =
      Proj.toTwistingSheaf (A.gradedSectionsGrading U.1) rfl
        (colimit.ι A.relativeProjGluingData.functor ⟨U.1, U.2⟩ ⁻¹ᵁ
          (A.relativeProjToBase ⁻¹ᵁ U.1))
        ⟨DirectSum.of _ 1 s1,
          A.of_mem_gradedSectionsGrading 1 _⟩ :=
    CommMon.π_app_relativeProjToTwistingSheaf_app A rfl ⟨U.1, U.2⟩ _
  erw [h3]
  show (Proj.twistingSheaf (A.gradedSectionsGrading U.1) 1).presheaf.map
        (eqToHom ((A.relativeProjCover.f ⟨U.1, U.2⟩).preimage_image_eq _).symm).op
        ((Proj.twistingSheaf (A.gradedSectionsGrading U.1) 1).presheaf.map
          (homOfLE ((A.relativeProjCover.f ⟨U.1, U.2⟩).preimage_mono ((A.relativeProjCover.f ⟨U.1, U.2⟩).image_preimage_le _))).op
          (Proj.toTwistingSheaf (A.gradedSectionsGrading U.1) rfl _
            ⟨DirectSum.of _ 1 _, _⟩)) = _
  erw [Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf]
  · exact Nat.cast_one
  · exact homOfLE le_rfl
  · exact Nat.cast_one


set_option backward.isDefEq.respectTransparency.types false in
/-- The deformation hyperplane quotient, transported from the universal degree-one quotient
along the exceptional projective-bundle isomorphism and the tautological comparison. -/
noncomputable def deformationHyperplaneQuotientOf {S : Scheme} {X : Over S}
    {I : X.left.IdealSheafData}
    (model : (Σ T : Grp (Over S), ModObj T.X Pline[S]) := standardProjectiveLineScalingAction S)
    (g : degenerationGeometry (S := S) X I model) :
    (Scheme.Modules.pullback ((masterExceptionalProj (X ⊗ Pline[S]) (C[X,I])).left ≫
      g.centerIso.hom)).obj
        (biprod (C := I.subscheme.Modules) (Scheme.Hom.conormal I.subschemeι).obj (𝟙_ I.subscheme.Modules)) ⟶
      ((InvertibleSheaf.pullback (C[X,I]).exceptionalDivisor.subschemeι).obj
        g.deformationCartier.toInvertibleSheaf).obj :=
  let e := g.deformationExceptional
  let he := g.deformationExceptional_over
  let F : I.subscheme.Modules :=
    biprod (C := I.subscheme.Modules) (Scheme.Hom.conormal I.subschemeι).obj (𝟙_ I.subscheme.Modules)
  let D : TauCeti.AlgebraicGeometry.QuasicoherentSheaf I.subscheme := ⟨F, g.sumQC⟩
  ((Scheme.Modules.pullbackCongr he).inv.app F ≫
    (Scheme.Modules.pullbackComp e.hom
      (@Scheme.Modules.projectiveBundleπ _ F g.sumQC)).inv.app F ≫
    (Scheme.Modules.pullback e.hom).map (HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient D) ≫
    g.deformationTautologicalIso.hom.hom)

/-- The ordinary hyperplane quotient is epi, transported from the universal quotient. -/
theorem ordinaryHyperplaneQuotientOf_epi {S : Scheme} {X : Over S}
    {I : X.left.IdealSheafData}
    (model : (Σ T : Grp (Over S), ModObj T.X Pline[S]) := standardProjectiveLineScalingAction S)
    (g : degenerationGeometry (S := S) X I model) :
    Epi (ordinaryHyperplaneQuotientOf (model := model) g) := by
  let e := g.ordinaryExceptional
  let he := g.ordinaryExceptional_over
  let F : I.subscheme.Modules := (Scheme.Hom.conormal I.subschemeι).obj
  let D : TauCeti.AlgebraicGeometry.QuasicoherentSheaf I.subscheme := ⟨F, g.conormalQC⟩
  let f1 := (Scheme.Modules.pullbackCongr he).inv.app F
  let f2 := (Scheme.Modules.pullbackComp e.hom
      (@Scheme.Modules.projectiveBundleπ _ F g.conormalQC)).inv.app F
  let q := Stack.schemeQuasicoherentDegreeOneQuotient D
  let f3 := (Scheme.Modules.pullback e.hom).map q
  let f4 := g.ordinaryTautologicalIso.hom.hom
  have h1 : Epi f1 := by
    haveI : IsIso f1 :=
      inferInstanceAs (IsIso (((Scheme.Modules.pullbackCongr he).app F).inv))
    infer_instance
  have h2 : Epi f2 := by
    haveI : IsIso f2 :=
      inferInstanceAs (IsIso (((Scheme.Modules.pullbackComp e.hom
        (@Scheme.Modules.projectiveBundleπ _ F g.conormalQC)).app F).inv))
    infer_instance
  have hQ : Epi (Stack.schemeQuasicoherentDegreeOneQuotient D) :=
    Stack.schemeTautologicalQuotient_epi D
  have h3 : Epi f3 := by
    haveI := hQ
    exact Stack.schemeModulesPullback_map_epi e.hom q
  have h4 : Epi f4 := by
    haveI : IsIso f4 :=
      IsIso.mk ⟨g.ordinaryTautologicalIso.inv.hom,
        ObjectProperty.isoHom_inv_id_hom g.ordinaryTautologicalIso,
        ObjectProperty.isoInv_hom_id_hom g.ordinaryTautologicalIso⟩
    infer_instance
  change Epi (f1 ≫ f2 ≫ f3 ≫ f4)
  exact epi_comp' h1 (epi_comp' h2 (epi_comp' h3 h4))

set_option backward.isDefEq.respectTransparency.types false in
/-- The deformation hyperplane quotient is epi, transported from the universal quotient. -/
theorem deformationHyperplaneQuotientOf_epi {S : Scheme} {X : Over S}
    {I : X.left.IdealSheafData}
    (model : (Σ T : Grp (Over S), ModObj T.X Pline[S]) := standardProjectiveLineScalingAction S)
    (g : degenerationGeometry (S := S) X I model) :
    Epi (deformationHyperplaneQuotientOf (model := model) g) := by
  let e := g.deformationExceptional
  let he := g.deformationExceptional_over
  let F : I.subscheme.Modules :=
    biprod (C := I.subscheme.Modules) (Scheme.Hom.conormal I.subschemeι).obj (𝟙_ I.subscheme.Modules)
  let D : TauCeti.AlgebraicGeometry.QuasicoherentSheaf I.subscheme := ⟨F, g.sumQC⟩
  let f1 := (Scheme.Modules.pullbackCongr he).inv.app F
  let f2 := (Scheme.Modules.pullbackComp e.hom
      (@Scheme.Modules.projectiveBundleπ _ F g.sumQC)).inv.app F
  let q := Stack.schemeQuasicoherentDegreeOneQuotient D
  let f3 := (Scheme.Modules.pullback e.hom).map q
  let f4 := g.deformationTautologicalIso.hom.hom
  have h1 : Epi f1 := by
    haveI : IsIso f1 :=
      inferInstanceAs (IsIso (((Scheme.Modules.pullbackCongr he).app F).inv))
    infer_instance
  have h2 : Epi f2 := by
    haveI : IsIso f2 :=
      inferInstanceAs (IsIso (((Scheme.Modules.pullbackComp e.hom
        (@Scheme.Modules.projectiveBundleπ _ F g.sumQC)).app F).inv))
    infer_instance
  have hQ : Epi (Stack.schemeQuasicoherentDegreeOneQuotient D) :=
    Stack.schemeTautologicalQuotient_epi D
  have h3 : Epi f3 := by
    haveI := hQ
    exact Stack.schemeModulesPullback_map_epi e.hom q
  have h4 : Epi f4 := by
    haveI : IsIso f4 :=
      IsIso.mk ⟨g.deformationTautologicalIso.inv.hom,
        ObjectProperty.isoHom_inv_id_hom g.deformationTautologicalIso,
        ObjectProperty.isoInv_hom_id_hom g.deformationTautologicalIso⟩
    infer_instance
  change Epi (f1 ≫ f2 ≫ f3 ≫ f4)
  exact epi_comp' h1 (epi_comp' h2 (epi_comp' h3 h4))

set_option backward.isDefEq.respectTransparency.types false in
/-- The ordinary quotient on projective charts, the chart formula of the universal quotient. -/
theorem ordinaryHyperplaneQuotientOf_on_charts {S : Scheme} {X : Over S}
    {I : X.left.IdealSheafData}
    (model : (Σ T : Grp (Over S), ModObj T.X Pline[S]) := standardProjectiveLineScalingAction S)
    (g : degenerationGeometry (S := S) X I model) :
    let E := I.exceptionalDivisor
    let L := ((InvertibleSheaf.pullback E.subschemeι).obj g.ordinaryCartier.toInvertibleSheaf).obj
    let F : Scheme.Modules I.subscheme := (Scheme.Hom.conormal I.subschemeι).obj
    let πD : E.subscheme ⟶ I.subscheme := (masterExceptionalProj X I).left
    letI := g.conormalQC
    ∀ U : I.subscheme.affineOpens,
      let f := colimit.ι (projectiveBundleGluingData F).functor U ≫ g.ordinaryExceptional.inv
      ∃ (h : ⊤ ≤ f ⁻¹ᵁ (πD ⁻¹ᵁ U.1))
        (e : (Scheme.Modules.pullback f).obj L ≅
          Proj.twistingSheaf (SymmetricAlgebra.grading Γ(I.subscheme, U) Γ(F, U)) 1),
        ∀ m : Γ(F, U),
          e.hom.app ⊤ (f.pullbackSectionsLE L (πD ⁻¹ᵁ U.1) ⊤ h
            ((ordinaryHyperplaneQuotientOf (model := model) g).app (πD ⁻¹ᵁ U.1) (πD.pullbackSections F U.1 m))) =
              Proj.toTwistingSheaf _ (j := 1) rfl ⊤
                ⟨SymmetricAlgebra.ι Γ(I.subscheme, U) Γ(F, U) m, by
                  simp [SymmetricAlgebra.grading]⟩ := by
  intro E L F πD U f
  haveI := g.conormalQC
  set D : QuasicoherentSheaf I.subscheme := ⟨F, g.conormalQC⟩ with hD
  set eE := g.ordinaryExceptional with heE
  set π := @Scheme.Modules.projectiveBundleπ I.subscheme F g.conormalQC with hπdef
  set c := colimit.ι (projectiveBundleGluingData F).functor U with hcdef
  have he : eE.hom ≫ π = πD := g.ordinaryExceptional_over
  have hcπ : c ≫ π = (projectiveBundleGluingData F).natTrans.app U ≫
      I.subscheme.directedAffineCover.f U := by
    rw [hcdef, hπdef]
    apply Scheme.Cover.RelativeGluingData.ι_toBase
  have htopU : c ⁻¹ᵁ (π ⁻¹ᵁ U.1) = ⊤ := by
    have hι : (U.1.ι ⁻¹ᵁ U.1) = ⊤ := AlgebraicGeometry.Scheme.Opens.ι_preimage_self U.1
    have e1 : c ⁻¹ᵁ (π ⁻¹ᵁ U.1) = (c ≫ π) ⁻¹ᵁ U.1 := rfl
    rw [e1, hcπ, Scheme.directedAffineCover_f]
    exact congrArg (fun W => (projectiveBundleGluingData F).natTrans.app U ⁻¹ᵁ W) hι
  have heinvπD : eE.inv ≫ πD = π := by
    rw [← he]
    simp
  have hfπD : f ≫ πD = c ≫ π := by
    calc f ≫ πD = c ≫ (eE.inv ≫ πD) := Category.assoc _ _ _
      _ = c ≫ π := congrArg (c ≫ ·) heinvπD
  have hh : ⊤ ≤ f ⁻¹ᵁ (πD ⁻¹ᵁ U.1) := by
    show ⊤ ≤ (f ≫ πD) ⁻¹ᵁ U.1
    rw [hfπD]
    exact le_of_eq htopU.symm
  obtain ⟨cU, hcU⟩ := tautologicalO1_chart_canonical D πD eE he U hh
  set tIso : ((InvertibleSheaf.pullback eE.hom).obj (Stack.schemeTautologicalO1 D)).obj ≅ L :=
    ⟨g.ordinaryTautologicalIso.hom.hom, g.ordinaryTautologicalIso.inv.hom,
      ObjectProperty.isoHom_inv_id_hom g.ordinaryTautologicalIso,
      ObjectProperty.isoInv_hom_id_hom g.ordinaryTautologicalIso⟩ with htIso
  refine ⟨hh, (Scheme.Modules.pullback f).mapIso tIso.symm ≪≫ cU, ?_⟩
  intro m
  have hQdef : ordinaryHyperplaneQuotientOf (model := model) g =
      (Scheme.Modules.pullbackCongr he).inv.app F ≫
      (Scheme.Modules.pullbackComp eE.hom π).inv.app F ≫
      (Scheme.Modules.pullback eE.hom).map (Stack.schemeQuasicoherentDegreeOneQuotient D) ≫
      g.ordinaryTautologicalIso.hom.hom := rfl
  have hA1 : ((Scheme.Modules.pullbackCongr he).inv.app F).app (πD ⁻¹ᵁ U.1)
        (πD.pullbackSections F U.1 m) =
      (eE.hom ≫ π).pullbackSectionsLE F U.1 (πD ⁻¹ᵁ U.1)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm) m := by
    show ((Scheme.Modules.pullbackCongr he.symm).hom.app F).app (πD ⁻¹ᵁ U.1)
        (πD.pullbackSections F U.1 m) = _
    erw [← Scheme.Hom.pullbackSectionsLE_self]
    exact Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _ he.symm m
  have hA2 : ((Scheme.Modules.pullbackComp eE.hom π).inv.app F).app (πD ⁻¹ᵁ U.1)
        ((eE.hom ≫ π).pullbackSectionsLE F U.1 (πD ⁻¹ᵁ U.1)
          (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm) m) =
      eE.hom.pullbackSectionsLE ((Scheme.Modules.pullback π).obj F) (π ⁻¹ᵁ U.1) (πD ⁻¹ᵁ U.1)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm)
        (π.pullbackSectionsLE F U.1 (π ⁻¹ᵁ U.1) le_rfl m) :=
    Scheme.Hom.pullbackSectionsLE_comp π F U.1 eE.hom (π ⁻¹ᵁ U.1) le_rfl
      (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm) m
  have hA3 : ((Scheme.Modules.pullback eE.hom).map
        (Stack.schemeQuasicoherentDegreeOneQuotient D)).app (πD ⁻¹ᵁ U.1)
        (eE.hom.pullbackSectionsLE ((Scheme.Modules.pullback π).obj F) (π ⁻¹ᵁ U.1) (πD ⁻¹ᵁ U.1)
          (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm)
          (π.pullbackSectionsLE F U.1 (π ⁻¹ᵁ U.1) le_rfl m)) =
      eE.hom.pullbackSectionsLE (Stack.schemeTautologicalO1 D).obj (π ⁻¹ᵁ U.1) (πD ⁻¹ᵁ U.1)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm)
        ((Stack.schemeQuasicoherentDegreeOneQuotient D).app (π ⁻¹ᵁ U.1)
          (π.pullbackSections F U.1 m)) := by
    erw [Scheme.Hom.pullbackSectionsLE_self]
    exact Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _
  have hQsec : (ordinaryHyperplaneQuotientOf (model := model) g).app (πD ⁻¹ᵁ U.1)
        (πD.pullbackSections F U.1 m) =
      g.ordinaryTautologicalIso.hom.hom.app (πD ⁻¹ᵁ U.1)
        (eE.hom.pullbackSectionsLE (Stack.schemeTautologicalO1 D).obj (π ⁻¹ᵁ U.1) (πD ⁻¹ᵁ U.1)
          (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm)
          ((Stack.schemeQuasicoherentDegreeOneQuotient D).app (π ⁻¹ᵁ U.1)
            (π.pullbackSections F U.1 m))) := by
    rw [hQdef]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hA1, hA2, hA3]
    rfl
  have htautcancel : ∀ {V} (x : Γ((Scheme.Modules.pullback eE.hom).obj
        (Stack.schemeTautologicalO1 D).obj, V)),
      g.ordinaryTautologicalIso.inv.hom.app V
        (g.ordinaryTautologicalIso.hom.hom.app V x) = x := by
    intro V x
    exact congrArg (fun φ => Scheme.Modules.Hom.app φ V x)
      (ObjectProperty.isoHom_inv_id_hom g.ordinaryTautologicalIso)
  have hqCansec : ((Scheme.Modules.pullbackCongr he).inv.app F ≫
        (Scheme.Modules.pullbackComp eE.hom π).inv.app F ≫
        (Scheme.Modules.pullback eE.hom).map (Stack.schemeQuasicoherentDegreeOneQuotient D) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj eE.hom (Stack.schemeTautologicalO1 D)).symm).app
        (πD ⁻¹ᵁ U.1) (πD.pullbackSections F U.1 m) =
      eE.hom.pullbackSectionsLE (Stack.schemeTautologicalO1 D).obj (π ⁻¹ᵁ U.1) (πD ⁻¹ᵁ U.1)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm)
        ((Stack.schemeQuasicoherentDegreeOneQuotient D).app (π ⁻¹ᵁ U.1)
          (π.pullbackSections F U.1 m)) := by
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hA1, hA2, hA3]
    rfl
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, htIso,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_naturality, hQsec]
  rw [htautcancel]
  rw [← hcU m]
  congr 1
  rw [Scheme.Hom.pullbackSectionsLE_naturality]
  exact (congrArg (fun s => f.pullbackSectionsLE
    ((InvertibleSheaf.pullback eE.hom).obj (Stack.schemeTautologicalO1 D)).obj
    (πD ⁻¹ᵁ U.1) ⊤ hh s) hqCansec).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- The deformation quotient on projective charts, the chart formula of the universal quotient. -/
theorem deformationHyperplaneQuotientOf_on_charts {S : Scheme} {X : Over S}
    {I : X.left.IdealSheafData}
    (model : (Σ T : Grp (Over S), ModObj T.X Pline[S]) := standardProjectiveLineScalingAction S)
    (g : degenerationGeometry (S := S) X I model) :
    let E := (C[X,I]).exceptionalDivisor
    let L := ((InvertibleSheaf.pullback E.subschemeι).obj g.deformationCartier.toInvertibleSheaf).obj
    let F : I.subscheme.Modules :=
      biprod (C := I.subscheme.Modules) (Scheme.Hom.conormal I.subschemeι).obj (𝟙_ I.subscheme.Modules)
    let πD : E.subscheme ⟶ I.subscheme := (masterExceptionalProj (X ⊗ Pline[S]) (C[X,I])).left ≫
      g.centerIso.hom
    letI := g.sumQC
    ∀ U : I.subscheme.affineOpens,
      let f := colimit.ι (projectiveBundleGluingData F).functor U ≫ g.deformationExceptional.inv
      ∃ (h : ⊤ ≤ f ⁻¹ᵁ (πD ⁻¹ᵁ U.1))
        (e : (Scheme.Modules.pullback f).obj L ≅
          Proj.twistingSheaf (SymmetricAlgebra.grading Γ(I.subscheme, U) Γ(F, U)) 1),
        ∀ m : Γ(F, U),
          e.hom.app ⊤ (f.pullbackSectionsLE L (πD ⁻¹ᵁ U.1) ⊤ h
            ((deformationHyperplaneQuotientOf (model := model) g).app (πD ⁻¹ᵁ U.1) (πD.pullbackSections F U.1 m))) =
              Proj.toTwistingSheaf _ (j := 1) rfl ⊤
                ⟨SymmetricAlgebra.ι Γ(I.subscheme, U) Γ(F, U) m, by
                  simp [SymmetricAlgebra.grading]⟩ := by
  intro E L F πD U f
  haveI := g.sumQC
  set D : QuasicoherentSheaf I.subscheme := ⟨F, g.sumQC⟩ with hD
  set eE := g.deformationExceptional with heE
  set π := @Scheme.Modules.projectiveBundleπ I.subscheme F g.sumQC with hπdef
  set c := colimit.ι (projectiveBundleGluingData F).functor U with hcdef
  have he : eE.hom ≫ π = πD := g.deformationExceptional_over
  have hcπ : c ≫ π = (projectiveBundleGluingData F).natTrans.app U ≫
      I.subscheme.directedAffineCover.f U := by
    rw [hcdef, hπdef]
    apply Scheme.Cover.RelativeGluingData.ι_toBase
  have htopU : c ⁻¹ᵁ (π ⁻¹ᵁ U.1) = ⊤ := by
    have hι : (U.1.ι ⁻¹ᵁ U.1) = ⊤ := AlgebraicGeometry.Scheme.Opens.ι_preimage_self U.1
    have e1 : c ⁻¹ᵁ (π ⁻¹ᵁ U.1) = (c ≫ π) ⁻¹ᵁ U.1 := rfl
    rw [e1, hcπ, Scheme.directedAffineCover_f]
    exact congrArg (fun W => (projectiveBundleGluingData F).natTrans.app U ⁻¹ᵁ W) hι
  have heinvπD : eE.inv ≫ πD = π := by
    rw [← he]
    simp
  have hfπD : f ≫ πD = c ≫ π := by
    calc f ≫ πD = c ≫ (eE.inv ≫ πD) := Category.assoc _ _ _
      _ = c ≫ π := congrArg (c ≫ ·) heinvπD
  have hh : ⊤ ≤ f ⁻¹ᵁ (πD ⁻¹ᵁ U.1) := by
    show ⊤ ≤ (f ≫ πD) ⁻¹ᵁ U.1
    rw [hfπD]
    exact le_of_eq htopU.symm
  obtain ⟨cU, hcU⟩ := tautologicalO1_chart_canonical D πD eE he U hh
  set tIso : ((InvertibleSheaf.pullback eE.hom).obj (Stack.schemeTautologicalO1 D)).obj ≅ L :=
    ⟨g.deformationTautologicalIso.hom.hom, g.deformationTautologicalIso.inv.hom,
      ObjectProperty.isoHom_inv_id_hom g.deformationTautologicalIso,
      ObjectProperty.isoInv_hom_id_hom g.deformationTautologicalIso⟩ with htIso
  refine ⟨hh, (Scheme.Modules.pullback f).mapIso tIso.symm ≪≫ cU, ?_⟩
  intro m
  have hQdef : deformationHyperplaneQuotientOf (model := model) g =
      (Scheme.Modules.pullbackCongr he).inv.app F ≫
      (Scheme.Modules.pullbackComp eE.hom π).inv.app F ≫
      (Scheme.Modules.pullback eE.hom).map (Stack.schemeQuasicoherentDegreeOneQuotient D) ≫
      g.deformationTautologicalIso.hom.hom := rfl
  have hA1 : ((Scheme.Modules.pullbackCongr he).inv.app F).app (πD ⁻¹ᵁ U.1)
        (πD.pullbackSections F U.1 m) =
      (eE.hom ≫ π).pullbackSectionsLE F U.1 (πD ⁻¹ᵁ U.1)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm) m := by
    show ((Scheme.Modules.pullbackCongr he.symm).hom.app F).app (πD ⁻¹ᵁ U.1)
        (πD.pullbackSections F U.1 m) = _
    erw [← Scheme.Hom.pullbackSectionsLE_self]
    exact Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _ he.symm m
  have hA2 : ((Scheme.Modules.pullbackComp eE.hom π).inv.app F).app (πD ⁻¹ᵁ U.1)
        ((eE.hom ≫ π).pullbackSectionsLE F U.1 (πD ⁻¹ᵁ U.1)
          (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm) m) =
      eE.hom.pullbackSectionsLE ((Scheme.Modules.pullback π).obj F) (π ⁻¹ᵁ U.1) (πD ⁻¹ᵁ U.1)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm)
        (π.pullbackSectionsLE F U.1 (π ⁻¹ᵁ U.1) le_rfl m) :=
    Scheme.Hom.pullbackSectionsLE_comp π F U.1 eE.hom (π ⁻¹ᵁ U.1) le_rfl
      (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm) m
  have hA3 : ((Scheme.Modules.pullback eE.hom).map
        (Stack.schemeQuasicoherentDegreeOneQuotient D)).app (πD ⁻¹ᵁ U.1)
        (eE.hom.pullbackSectionsLE ((Scheme.Modules.pullback π).obj F) (π ⁻¹ᵁ U.1) (πD ⁻¹ᵁ U.1)
          (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm)
          (π.pullbackSectionsLE F U.1 (π ⁻¹ᵁ U.1) le_rfl m)) =
      eE.hom.pullbackSectionsLE (Stack.schemeTautologicalO1 D).obj (π ⁻¹ᵁ U.1) (πD ⁻¹ᵁ U.1)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm)
        ((Stack.schemeQuasicoherentDegreeOneQuotient D).app (π ⁻¹ᵁ U.1)
          (π.pullbackSections F U.1 m)) := by
    erw [Scheme.Hom.pullbackSectionsLE_self]
    exact Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _
  have hQsec : (deformationHyperplaneQuotientOf (model := model) g).app (πD ⁻¹ᵁ U.1)
        (πD.pullbackSections F U.1 m) =
      g.deformationTautologicalIso.hom.hom.app (πD ⁻¹ᵁ U.1)
        (eE.hom.pullbackSectionsLE (Stack.schemeTautologicalO1 D).obj (π ⁻¹ᵁ U.1) (πD ⁻¹ᵁ U.1)
          (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm)
          ((Stack.schemeQuasicoherentDegreeOneQuotient D).app (π ⁻¹ᵁ U.1)
            (π.pullbackSections F U.1 m))) := by
    rw [hQdef]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hA1, hA2, hA3]
    rfl
  have htautcancel : ∀ {V} (x : Γ((Scheme.Modules.pullback eE.hom).obj
        (Stack.schemeTautologicalO1 D).obj, V)),
      g.deformationTautologicalIso.inv.hom.app V
        (g.deformationTautologicalIso.hom.hom.app V x) = x := by
    intro V x
    exact congrArg (fun φ => Scheme.Modules.Hom.app φ V x)
      (ObjectProperty.isoHom_inv_id_hom g.deformationTautologicalIso)
  have hqCansec : ((Scheme.Modules.pullbackCongr he).inv.app F ≫
        (Scheme.Modules.pullbackComp eE.hom π).inv.app F ≫
        (Scheme.Modules.pullback eE.hom).map (Stack.schemeQuasicoherentDegreeOneQuotient D) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj eE.hom (Stack.schemeTautologicalO1 D)).symm).app
        (πD ⁻¹ᵁ U.1) (πD.pullbackSections F U.1 m) =
      eE.hom.pullbackSectionsLE (Stack.schemeTautologicalO1 D).obj (π ⁻¹ᵁ U.1) (πD ⁻¹ᵁ U.1)
        (le_of_eq (congrArg (fun f => f ⁻¹ᵁ U.1) he).symm)
        ((Stack.schemeQuasicoherentDegreeOneQuotient D).app (π ⁻¹ᵁ U.1)
          (π.pullbackSections F U.1 m)) := by
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hA1, hA2, hA3]
    rfl
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, htIso,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_naturality, hQsec]
  rw [htautcancel]
  rw [← hcU m]
  congr 1
  rw [Scheme.Hom.pullbackSectionsLE_naturality]
  exact (congrArg (fun s => f.pullbackSectionsLE
    ((InvertibleSheaf.pullback eE.hom).obj (Stack.schemeTautologicalO1 D)).obj
    (πD ⁻¹ᵁ U.1) ⊤ hh s) hqCansec).symm

end HodgeAtoms
