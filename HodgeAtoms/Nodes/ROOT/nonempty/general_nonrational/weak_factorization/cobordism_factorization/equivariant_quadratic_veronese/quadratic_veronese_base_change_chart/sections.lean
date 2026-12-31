module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.Map
public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Veronese
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart_aux
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.SymmetricPower.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

theorem quadraticVeroneseBaseChangeChart_chart {T : Scheme} (E : QuasicoherentSheaf T)
    (W : T.affineOpens) :
      colimit.ι (projectiveBundleGluingData E.obj).functor W ≫ quadraticVeroneseMap E =
        (Stack.projectiveBundleChartToRelProj E W ≫
          (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra T).obj E) 2 ⟨W.1, W.2⟩).inv ≫
          Proj.map (CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom E).hom
            (W : T.Opens)) (HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦ have := quadraticVeroneseAlgebraHom_epi E i hi; CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi (quadraticVeroneseAlgebraHom E).hom (W : T.Opens) W.2 i) ≫
          Stack.projectiveBundleChartFromRelProj
            ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩ ⟨W.1, W.2⟩) ≫
        colimit.ι (projectiveBundleGluingData
          ((SheafOfModules.symmetricPower T.sheaf 2).obj E.obj)).functor W := by
  let D₂ : QuasicoherentSheaf T :=
    ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩
  let A := (gradedSymmetricAlgebra T).obj E
  let B := (gradedSymmetricAlgebra T).obj D₂
  let φ : B.obj ⟶ (veroneseGradedAlgebra A 2).obj :=
    (quadraticVeroneseAlgebraHom E).hom
  have hφ : ∀ (U : T.Opens), IsAffineOpen U →
      HomogeneousIdeal.irrelevant
          ((veroneseGradedAlgebra A 2).obj.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U) :=
    fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
      have := quadraticVeroneseAlgebraHom_epi E i hi
      CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi φ U hU i
  have h1 : colimit.ι (projectiveBundleGluingData E.obj).functor W ≫
        (Stack.projectiveBundleIsoRelativeProj E).hom =
      Stack.projectiveBundleChartToRelProj E W ≫
        colimit.ι A.obj.relativeProjGluingData.functor ⟨W.1, W.2⟩ :=
    colimit.ι_desc _ _
  have h2 : colimit.ι A.obj.relativeProjGluingData.functor ⟨W.1, W.2⟩ ≫
        ((Over.forget T).mapIso (relativeProjVeroneseIso A 2)).inv =
      (relativeProjVeroneseChartIso A 2 ⟨W.1, W.2⟩).inv ≫
        colimit.ι (veroneseGradedAlgebra A 2).obj.relativeProjGluingData.functor
          ⟨W.1, W.2⟩ := by
    have hc : colimit.ι (veroneseGradedAlgebra A 2).obj.relativeProjGluingData.functor
          ⟨W.1, W.2⟩ ≫ ((Over.forget T).mapIso (relativeProjVeroneseIso A 2)).hom =
        (relativeProjVeroneseChartIso A 2 ⟨W.1, W.2⟩).hom ≫
          colimit.ι A.obj.relativeProjGluingData.functor ⟨W.1, W.2⟩ :=
      relativeProjVeroneseIso_cover_hom A 2 ⟨W.1, W.2⟩
    apply (cancel_mono ((Over.forget T).mapIso (relativeProjVeroneseIso A 2)).hom).mp
    exact (CategoryTheory.Category.assoc _ _ _).trans
      ((congrArg (colimit.ι A.obj.relativeProjGluingData.functor ⟨W.1, W.2⟩ ≫ ·)
        (Iso.inv_hom_id _)).trans ((CategoryTheory.Category.comp_id _).trans
        ((CategoryTheory.Category.id_comp _).symm.trans
          ((congrArg (· ≫ colimit.ι A.obj.relativeProjGluingData.functor ⟨W.1, W.2⟩)
            (Iso.inv_hom_id _).symm).trans
            ((CategoryTheory.Category.assoc _ _ _).trans
              ((congrArg ((relativeProjVeroneseChartIso A 2 ⟨W.1, W.2⟩).inv ≫ ·)
                hc.symm).trans (CategoryTheory.Category.assoc _ _ _).symm))))))
  have h3 : colimit.ι (veroneseGradedAlgebra A 2).obj.relativeProjGluingData.functor
        ⟨W.1, W.2⟩ ≫
        CommMon.relativeProjMap φ hφ =
      Proj.map (CommMon.gradedSectionsGradedHom φ
          (W : T.Opens)) (hφ (W : T.Opens) W.2) ≫
        colimit.ι B.obj.relativeProjGluingData.functor ⟨W.1, W.2⟩ :=
    CommMon.ι_relativeProjMap _ _ _
  have h4 : colimit.ι B.obj.relativeProjGluingData.functor ⟨W.1, W.2⟩ ≫
        (Stack.projectiveBundleIsoRelativeProj D₂).inv =
      Stack.projectiveBundleChartFromRelProj D₂ ⟨W.1, W.2⟩ ≫
        colimit.ι (projectiveBundleGluingData D₂.obj).functor W :=
    colimit.ι_desc _ _
  have hdef : colimit.ι (projectiveBundleGluingData E.obj).functor W ≫
        quadraticVeroneseMap E =
      colimit.ι (projectiveBundleGluingData E.obj).functor W ≫
        ((Stack.projectiveBundleIsoRelativeProj E).hom ≫
          ((Over.forget T).mapIso (relativeProjVeroneseIso A 2)).inv ≫
          CommMon.relativeProjMap φ hφ ≫
          (Stack.projectiveBundleIsoRelativeProj D₂).inv) :=
    congrArg (colimit.ι (projectiveBundleGluingData E.obj).functor W ≫ ·)
      (quadraticVeroneseMap_def E)
  refine hdef.trans ?_
  exact ((congrArg (· ≫ (Stack.projectiveBundleIsoRelativeProj D₂).inv)
      (congrArg (· ≫ CommMon.relativeProjMap φ hφ)
        (congrArg (· ≫ ((Over.forget T).mapIso (relativeProjVeroneseIso A 2)).inv) h1))).trans
    ((congrArg (· ≫ (Stack.projectiveBundleIsoRelativeProj D₂).inv)
      (congrArg (· ≫ CommMon.relativeProjMap φ hφ)
        (CategoryTheory.Category.assoc _ _ _))).trans
    ((congrArg (· ≫ (Stack.projectiveBundleIsoRelativeProj D₂).inv)
      (congrArg (· ≫ CommMon.relativeProjMap φ hφ)
        (congrArg (Stack.projectiveBundleChartToRelProj E W ≫ ·) h2))).trans
    ((congrArg (· ≫ (Stack.projectiveBundleIsoRelativeProj D₂).inv)
      (CategoryTheory.Category.assoc _ _ _)).trans
    ((congrArg (· ≫ (Stack.projectiveBundleIsoRelativeProj D₂).inv)
      (congrArg (Stack.projectiveBundleChartToRelProj E W ≫ ·)
        (CategoryTheory.Category.assoc _ _ _))).trans
    ((congrArg (· ≫ (Stack.projectiveBundleIsoRelativeProj D₂).inv)
      (congrArg (Stack.projectiveBundleChartToRelProj E W ≫ ·)
        (congrArg ((relativeProjVeroneseChartIso A 2 ⟨W.1, W.2⟩).inv ≫ ·) h3))).trans
    ((CategoryTheory.Category.assoc _ _ _).trans
    ((congrArg (Stack.projectiveBundleChartToRelProj E W ≫ ·)
      (CategoryTheory.Category.assoc _ _ _)).trans
    ((congrArg (Stack.projectiveBundleChartToRelProj E W ≫ ·)
      (congrArg ((relativeProjVeroneseChartIso A 2 ⟨W.1, W.2⟩).inv ≫ ·)
        (CategoryTheory.Category.assoc _ _ _))).trans
    ((congrArg (Stack.projectiveBundleChartToRelProj E W ≫ ·)
      (congrArg ((relativeProjVeroneseChartIso A 2 ⟨W.1, W.2⟩).inv ≫ ·)
        (congrArg (Proj.map (CommMon.gradedSectionsGradedHom φ (W : T.Opens))
          (hφ (W : T.Opens) W.2) ≫ ·) h4))).trans
    ((CategoryTheory.Category.assoc _ _ _).symm.trans
    ((congrArg ((Stack.projectiveBundleChartToRelProj E W ≫
        (relativeProjVeroneseChartIso A 2 ⟨W.1, W.2⟩).inv) ≫ ·)
      (CategoryTheory.Category.assoc _ _ _).symm).trans
    ((CategoryTheory.Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ colimit.ι (projectiveBundleGluingData D₂.obj).functor W)
      (CategoryTheory.Category.assoc _ _ _).symm))))))))))))))

/-- Irrelevant-ideal condition for a pullback graded map through an isomorphism. -/
theorem quadraticVeroneseBaseChangeChart_irr_pullback_comp_iso {X Y : Scheme} (f : Y ⟶ X)
    {A : GradedQuasicoherentAlgebra X} {A' : GradedQuasicoherentAlgebra Y}
    (t : (GradedQuasicoherentAlgebra.pullback f).obj A ≅ A')
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
    HomogeneousIdeal.irrelevant (A'.obj.gradedSectionsGrading (V : Y.Opens)) ≤
      (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading (U : X.Opens))).map
        ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso t).hom (V : Y.Opens)).comp
          (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f A hVU)) :=
  HomogeneousIdeal.irrelevant_le_map_comp
    (GradedQuasicoherentAlgebra.irrelevant_le_map_pullbackGradedSectionsGradedHom A f hVU
      U.2 V.2)
    (CommMon.irrelevant_le_map_of_isIso ((ObjectProperty.ι _).mapIso t).hom (V : Y.Opens))

/-- Irrelevant-ideal condition for the Veronese pullback graded map. -/
theorem quadraticVeroneseBaseChangeChart_irr_veronese {X Y : Scheme}
    {A : GradedQuasicoherentAlgebra X} {A' : GradedQuasicoherentAlgebra Y}
    (U : X.affineOpens) (V : Y.affineOpens)
    (P : A.obj.gradedSectionsGrading (U : X.Opens) →+*ᵍ
      A'.obj.gradedSectionsGrading (V : Y.Opens))
    (hP : HomogeneousIdeal.irrelevant (A'.obj.gradedSectionsGrading (V : Y.Opens)) ≤
      (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading (U : X.Opens))).map P) :
    HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra A' 2).obj.gradedSectionsGrading (V : Y.Opens)) ≤
      (HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra A 2).obj.gradedSectionsGrading (U : X.Opens))).map
        (((veroneseSectionMaps A' 2).2 (V : Y.Opens)).comp
          ((TauCeti.GradedAlgebra.veroneseMap 2 P).comp
            ((veroneseSectionMaps A 2).1 (U : X.Opens)))) :=
  HomogeneousIdeal.irrelevant_le_map_comp
    (HomogeneousIdeal.irrelevant_le_map_comp
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (fun y => ⟨((veroneseSectionMaps A 2).2 (U : X.Opens)) y,
          (veroneseSectionMaps_inverse A 2 (U : X.Opens)).2 y⟩))
      (TauCeti.GradedAlgebra.irrelevant_le_map_veroneseMap 2 P hP))
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (fun y => ⟨((veroneseSectionMaps A' 2).1 (V : Y.Opens)) y,
        (veroneseSectionMaps_inverse A' 2 (V : Y.Opens)).1 y⟩))

/-- Swapping a commutative square of isomorphisms to its inverse form. -/
theorem quadraticVeroneseBaseChangeChart_iso_inv_congr {C1 C2 C3 C4 : Scheme}
    (i1 : C1 ≅ C2) (i2 : C3 ≅ C4) (u : C3 ⟶ C1) (v : C4 ⟶ C2)
    (h : u ≫ i1.hom = i2.hom ≫ v) :
    i2.inv ≫ u = v ≫ i1.inv := by
  apply (cancel_epi i2.hom).mp
  exact (((CategoryTheory.Category.assoc _ _ _).symm).trans ((congrArg (· ≫ u) (Iso.hom_inv_id _)).trans ((CategoryTheory.Category.id_comp _).trans (((CategoryTheory.Category.comp_id _).symm).trans ((congrArg (fun g => u ≫ g) (Iso.hom_inv_id _).symm).trans (((CategoryTheory.Category.assoc _ _ _).symm).trans ((congrArg (· ≫ i1.inv) h).trans (CategoryTheory.Category.assoc _ _ _))))))))

/-- The degree-one compatibility for `Sym D` under pullback, on graded sections. -/
theorem quadraticVeroneseBaseChangeChart_KA {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X) (Df : QuasicoherentSheaf Y)
    (hDf : (QuasicoherentSheaf.pullback f).obj D = Df)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
    (m : ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj D.obj) →ₛₗ[((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)]
      ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).obj Df.obj))
    (hm : ∀ s, m s = Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm ≫ eqToHom (congrArg (fun F : QuasicoherentSheaf Y => F.obj) hDf)) (V : Y.Opens) (f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU s)) :
    (Stack.symmetricAlgebraSectionsGradedHomInv Df (V : Y.Opens) V.2).comp ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫ eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj D) hVU)) =
      (SymmetricAlgebra.hironakaGradedMap ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m).comp
        (Stack.symmetricAlgebraSectionsGradedHomInv D (U : X.Opens) U.2) := by
  have heqIsoHom : ∀ {A B : Y.Modules} (h : A = B), (eqToIso h).hom = eqToHom h := by
    intro A B h
    cases h
    rfl
  have htiso : (pullbackGradedSymmetricAlgebraIso f D ≪≫
        eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf)) =
      (pullbackGradedSymmetricAlgebraIso f D ≪≫ (gradedSymmetricAlgebra Y).mapIso
        (ObjectProperty.isoMk _ (eqToIso (QuasicoherentSheaf.pullback_obj_obj f D) ≪≫
          eqToIso ((QuasicoherentSheaf.pullback_obj_obj f D).symm.trans (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf))))) := by
    apply Iso.ext
    apply ObjectProperty.hom_ext
    ext n
    have hcompl : ∀ {A B : GradedQuasicoherentAlgebra Y} (h : A = B) (n : ℕ),
        (eqToHom h).hom.hom.hom n = eqToHom (congrArg (fun G => G.obj.X n) h) := by
      intro A B h n
      cases h
      rfl
    have hcomp : ∀ {A B C : GradedQuasicoherentAlgebra Y} (φ : A ⟶ B) (ψ : B ⟶ C) (n : ℕ),
        (φ ≫ ψ).hom.hom.hom n = φ.hom.hom.hom n ≫ ψ.hom.hom.hom n := by
      intro A B C φ ψ n
      rfl
    have heqIsoHomG : ∀ {A B : GradedQuasicoherentAlgebra Y} (h : A = B),
        (eqToIso h).hom = eqToHom h := by
      intro A B h
      cases h
      rfl
    simp only [hcomp, Functor.mapIso_hom,
      gradedSymmetricAlgebra_map_hom_hom_hom,
      ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom, heqIsoHom, heqIsoHomG,
      Functor.map_comp, eqToHom_map, eqToHom_trans, hcompl]
    erw [Iso.trans_hom, heqIsoHom, heqIsoHom, Functor.map_comp, eqToHom_map, eqToHom_map,
      eqToHom_trans, eqToHom_trans, eqToHom_trans]
  have hm0proof : ∀ s, m s = (gradedSymmetricAlgebraXOneIso Df).hom.app (V : Y.Opens)
      ((((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫
          eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom.hom.hom 1).app
        (V : Y.Opens)
        ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
            ((gradedSymmetricAlgebra X).obj D) 1).symm).app (V : Y.Opens)
          (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj D).obj.X 1)
            (U : X.Opens) (V : Y.Opens) hVU
            ((gradedSymmetricAlgebraXOneIso D).inv.app (U : X.Opens) s)))) := by
    intro s
    have haux := quadraticVeroneseBaseChangeChart_pullback_degreeOne f D Df
      (eqToIso ((QuasicoherentSheaf.pullback_obj_obj f D).symm.trans (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf))) U V hVU s
    rw [htiso, hm s]
    erw [haux]
    erw [heqIsoHom, eqToHom_trans]
    exact (congrArg (fun ψ : Df.obj ⟶ Df.obj =>
      Scheme.Modules.Hom.app ψ (V : Y.Opens)
        (Scheme.Modules.Hom.app (eqToHom ((QuasicoherentSheaf.pullback_obj_obj f D).symm.trans
          (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf))) (V : Y.Opens)
          (f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU s)))
      (gradedSymmetricAlgebraXOneIso Df).inv_hom_id).symm
  exact quadraticVeroneseBaseChangeChart_general f D Df _ U V hVU m hm0proof

/-- The degree-one compatibility for `Sym (Sym² D)` under pullback, on graded sections. -/
theorem quadraticVeroneseBaseChangeChart_KB {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X) (Df : QuasicoherentSheaf Y)
    (hDf : (QuasicoherentSheaf.pullback f).obj D = Df)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
    [Df.obj.IsQuasicoherent]
    (c : (Scheme.Modules.pullback f).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj) ≅ ((SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj))
    (m₂ : ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj
        ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)) →ₛₗ[((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)]
      ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).obj ((SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj)))
    (hm₂ : ∀ s, m₂ s = (c.hom.app (V : Y.Opens))
      (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
        (U : X.Opens) (V : Y.Opens) hVU s)) :
    ((CommMon.gradedSectionsGradedHom ((pullbackGradedSymmetricAlgebraIso f ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ ≪≫ (gradedSymmetricAlgebra Y).mapIso (ObjectProperty.isoMk _ (eqToIso (QuasicoherentSheaf.pullback_obj_obj f ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) ≪≫ c)))).hom.hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) hVU)).comp (Stack.symmetricAlgebraSectionsGradedHom ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ (U : X.Opens) U.2) =
      (Stack.symmetricAlgebraSectionsGradedHom ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj, inferInstance⟩ (V : Y.Opens) V.2).comp
        (SymmetricAlgebra.hironakaGradedMap ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m₂) := by
  have hm0proof : ∀ s, m₂ s =
      (gradedSymmetricAlgebraXOneIso
        ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj, inferInstance⟩).hom.app
        (V : Y.Opens)
      ((((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f
          ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ ≪≫
          (gradedSymmetricAlgebra Y).mapIso (ObjectProperty.isoMk _
            (eqToIso (QuasicoherentSheaf.pullback_obj_obj f
              ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) ≪≫ c)))).hom.hom.hom 1).app
        (V : Y.Opens)
        ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
            ((gradedSymmetricAlgebra X).obj
              ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) 1).symm).app
          (V : Y.Opens)
          (f.pullbackSectionsLE
            (((gradedSymmetricAlgebra X).obj
              ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩).obj.X 1)
            (U : X.Opens) (V : Y.Opens) hVU
            ((gradedSymmetricAlgebraXOneIso
              ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩).inv.app
              (U : X.Opens) s)))) := by
    intro s
    have haux := quadraticVeroneseBaseChangeChart_pullback_degreeOne f
      ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩
      ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj, inferInstance⟩ c U V hVU s
    rw [hm₂ s]
    erw [haux]
    exact (congrArg (fun ψ : (⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj,
          inferInstance⟩ : QuasicoherentSheaf Y).obj ⟶
        (⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj,
          inferInstance⟩ : QuasicoherentSheaf Y).obj =>
      Scheme.Modules.Hom.app ψ (V : Y.Opens)
        (c.hom.app (V : Y.Opens)
          (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
            (U : X.Opens) (V : Y.Opens) hVU s)))
      (gradedSymmetricAlgebraXOneIso
        ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj, inferInstance⟩).inv_hom_id).symm
  have hB := quadraticVeroneseBaseChangeChart_general f
    ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩
    ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj, inferInstance⟩ _ U V hVU m₂ hm0proof
  have hId1 : ∀ z, (Stack.symmetricAlgebraSectionsGradedHomInv
        ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ (U : X.Opens) U.2)
      ((Stack.symmetricAlgebraSectionsGradedHom
        ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ (U : X.Opens) U.2) z) = z :=
    fun z => (gradedSymmetricAlgebraSectionsEquiv _ _).symm_apply_apply z
  have hId2 : ∀ z, (Stack.symmetricAlgebraSectionsGradedHom
        ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj, inferInstance⟩ (V : Y.Opens) V.2)
      ((Stack.symmetricAlgebraSectionsGradedHomInv
        ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj, inferInstance⟩ (V : Y.Opens) V.2) z) = z :=
    fun z => (gradedSymmetricAlgebraSectionsEquiv _ _).apply_symm_apply z
  apply GradedRingHom.ext
  intro x
  have h := DFunLike.congr_fun hB ((Stack.symmetricAlgebraSectionsGradedHom
    ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ (U : X.Opens) U.2) x)
  simp only [GradedRingHom.comp_apply] at h
  rw [hId1] at h
  show ((CommMon.gradedSectionsGradedHom ((pullbackGradedSymmetricAlgebraIso f
        ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ ≪≫
        (gradedSymmetricAlgebra Y).mapIso (ObjectProperty.isoMk _
          (eqToIso (QuasicoherentSheaf.pullback_obj_obj f
            ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) ≪≫ c)))).hom.hom
      (V : Y.Opens)).comp
      (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
        ((gradedSymmetricAlgebra X).obj
          ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) hVU))
      ((Stack.symmetricAlgebraSectionsGradedHom
        ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ (U : X.Opens) U.2) x) =
    (Stack.symmetricAlgebraSectionsGradedHom
      ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj, inferInstance⟩ (V : Y.Opens) V.2)
      ((SymmetricAlgebra.hironakaGradedMap
        ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m₂) x)
  exact (hId2 _).symm.trans (congrArg _ h)

end HodgeAtoms
