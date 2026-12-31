module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.schemeDegreeOneQuotient_universalQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.gradedSymmetricAlgebra_isGeneratedInDegreeOne
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveBundle__trivialDual_isIso
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Pulling back along `s = t ≫ f`, where `f ≫ e = 𝟙` and `s ≫ e = t`, then cancelling
`f` against `e`, is the composition identification for `s ≫ e`. -/
private theorem schemeQuotPullback_cancelIso {X Y Z : Scheme.{u}} (s : X ⟶ Y) (e : Y ⟶ Z)
    (f : Z ⟶ Y) (t : X ⟶ Z) (w : s ≫ e = t) (h : s = t ≫ f) (hf : f ≫ e = 𝟙 Z)
    (G : Z.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app ((Scheme.Modules.pullback e).obj G) ≫
        (Scheme.Modules.pullbackComp t f).inv.app ((Scheme.Modules.pullback e).obj G) ≫
        (Scheme.Modules.pullback t).map ((Scheme.Modules.pullbackComp f e).hom.app G ≫
          (Scheme.Modules.pullbackCongr hf).hom.app G ≫
            (Scheme.Modules.pullbackId Z).hom.app G) =
      (Scheme.Modules.pullbackComp s e).hom.app G ≫
        (Scheme.Modules.pullbackCongr w).hom.app G := by
  rw [Functor.map_comp, Functor.map_comp,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    Scheme.Modules.pseudofunctor_left_unitality_app,
    Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc]
  simp [Scheme.Modules.pullbackCongr, eqToHom_app]

/-- For a section `s` of `q = e ≫ p` with `s ≫ e = t`, the identifications of `M` with
`s^* q^* M` and with `t^* p^* M` agree. -/
private theorem schemeQuotPullback_sectionIso {X Y Z : Scheme.{u}} (s : X ⟶ Y) (e : Y ⟶ Z)
    (p : Z ⟶ X) (q : Y ⟶ X) (t : X ⟶ Z) (he : e ≫ p = q) (hs : s ≫ q = 𝟙 X)
    (w : s ≫ e = t) (ht : t ≫ p = 𝟙 X) (M : X.Modules) :
    (Scheme.Modules.pullbackId X).inv.app M ≫
        (Scheme.Modules.pullbackComp s q ≪≫ Scheme.Modules.pullbackCongr hs).inv.app M ≫
        (Scheme.Modules.pullback s).map
          ((Scheme.Modules.pullbackCongr he.symm).hom.app M) ≫
        (Scheme.Modules.pullback s).map ((Scheme.Modules.pullbackComp e p).inv.app M) ≫
        (Scheme.Modules.pullbackComp s e).hom.app ((Scheme.Modules.pullback p).obj M) ≫
        (Scheme.Modules.pullbackCongr w).hom.app ((Scheme.Modules.pullback p).obj M) =
      (Scheme.Modules.pullbackCompIsoId ht).inv.app M := by
  subst he w
  have h1 : (Scheme.Modules.pullbackCongr (rfl : e ≫ p = e ≫ p)).hom.app M = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  simp only [h1, CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
  rw [Iso.trans_inv, NatTrans.comp_app, Category.assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    Iso.inv_hom_id_app_assoc, Scheme.Modules.pullbackCompIsoId_inv_app]
  simp [Scheme.Modules.pullbackCongr, eqToHom_app]

/-- The pullback computation behind the graph section, for arbitrary schemes and modules:
`e` is an isomorphism with inverse `f`, `u : p^* M ⟶ G` is a quotient on the target of `e`,
and `ε` is its transport along `e`. -/
private theorem schemeQuotPullback_core {X Y Z : Scheme.{u}} (s : X ⟶ Y) (e : Y ⟶ Z)
    (f : Z ⟶ Y) (t : X ⟶ Z) (p : Z ⟶ X) (q : Y ⟶ X) (he : e ≫ p = q) (hs : s ≫ q = 𝟙 X)
    (w : s ≫ e = t) (h : s = t ≫ f) (hf : f ≫ e = 𝟙 Z) (ht : t ≫ p = 𝟙 X)
    (M : X.Modules) (G G' : Z.Modules) (hG : G = G') (u' : (Scheme.Modules.pullback p).obj M ⟶ G)
    (O : Y.Modules) (hO : O = (Scheme.Modules.pullback e).obj G')
    (ε : (Scheme.Modules.pullback q).obj M ⟶ O) (hO' : (Scheme.Modules.pullback e).obj G = O)
    (hε : (Scheme.Modules.pullbackCongr he.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp e p).inv.app M ≫ (Scheme.Modules.pullback e).map u' ≫
        eqToHom hO' = ε) :
    ((Scheme.Modules.pullbackId X).inv.app M ≫
          (Scheme.Modules.pullbackComp s q ≪≫ Scheme.Modules.pullbackCongr hs).inv.app M ≫
          (Scheme.Modules.pullback s).map ε) ≫
        ((Scheme.Modules.pullbackCongr h).app O ≪≫
          (Scheme.Modules.pullbackComp t f).symm.app O ≪≫
            (Scheme.Modules.pullback t).mapIso
              ((Scheme.Modules.pullback f).mapIso (eqToIso hO) ≪≫
                (Scheme.Modules.pullbackComp f e ≪≫ Scheme.Modules.pullbackCongr hf ≪≫
                  Scheme.Modules.pullbackId Z).app G' ≪≫ (eqToIso hG).symm)).hom =
      (Scheme.Modules.pullbackCompIsoId ht).inv.app M ≫ (Scheme.Modules.pullback t).map u' := by
  subst hG hO hε
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    eqToIso.hom, eqToIso.inv, eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp, Functor.map_comp, Category.assoc, NatTrans.comp_app]
  have hc := schemeQuotPullback_cancelIso s e f t w h hf G
  simp only [Functor.map_comp] at hc
  rw [hc]
  have hn := (Scheme.Modules.pullbackComp s e).hom.naturality u'
  have hn' := (Scheme.Modules.pullbackCongr w).hom.naturality u'
  dsimp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, hn',
    ← schemeQuotPullback_sectionIso s e p q t he hs w ht M]
  simp only [Category.assoc]

/-- The pullback computation for the degree-one quotient, with the sections and the
identification with the relative `Proj` as variables. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeQuot_pullback.0.HodgeAtoms.Stack.schemeQuotPullback_applied"]
theorem schemeQuotPullback_applied {T : Scheme.{u}} (F : FiniteLocallyFreeSheaf T)
    (eD : Scheme.Modules.projectiveBundle (dualQuasicoherent F).obj ≅
      ((gradedSymmetricAlgebra T).obj (dualQuasicoherent F)).obj.relativeProj)
    (heD : eD = projectiveBundleIsoRelativeProj (dualQuasicoherent F))
    (s : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent F).obj)
    (sTau : T ⟶ ((gradedSymmetricAlgebra T).obj (dualQuasicoherent F)).obj.relativeProj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent F).obj = 𝟙 T)
    (w : s ≫ eD.hom = sTau) (h : s = sTau ≫ eD.inv)
    (ht : sTau ≫ ((gradedSymmetricAlgebra T).obj (dualQuasicoherent F)).obj.relativeProjToBase = 𝟙 T)
    (hO : (schemeTautologicalO1 (dualQuasicoherent F)).obj = (Scheme.Modules.pullback eD.hom).obj
      (((gradedSymmetricAlgebra T).obj (dualQuasicoherent F)).obj.relativeProjTwistingSheaf 1))
    (hG : (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf T (dualQuasicoherent F).obj 1).obj =
      ((gradedSymmetricAlgebra T).obj (dualQuasicoherent F)).obj.relativeProjTwistingSheaf 1) :
    ((Scheme.Modules.pullbackId T).inv.app (dualQuasicoherent F).obj ≫
          (Scheme.Modules.pullbackComp s
              (Scheme.Modules.projectiveBundleπ (dualQuasicoherent F).obj) ≪≫
            Scheme.Modules.pullbackCongr hs).inv.app (dualQuasicoherent F).obj ≫
          (Scheme.Modules.pullback s).map (schemeDegreeOneQuotient F)) ≫
        ((Scheme.Modules.pullbackCongr h).app (schemeTautologicalO1 (dualQuasicoherent F)).obj ≪≫
          (Scheme.Modules.pullbackComp sTau eD.inv).symm.app
              (schemeTautologicalO1 (dualQuasicoherent F)).obj ≪≫
            (Scheme.Modules.pullback sTau).mapIso
              ((Scheme.Modules.pullback eD.inv).mapIso (eqToIso hO) ≪≫
                (Scheme.Modules.pullbackComp eD.inv eD.hom ≪≫
                  Scheme.Modules.pullbackCongr (Iso.inv_hom_id eD) ≪≫
                    Scheme.Modules.pullbackId _).app
                      (((gradedSymmetricAlgebra T).obj (dualQuasicoherent F)).obj.relativeProjTwistingSheaf 1) ≪≫ (eqToIso hG).symm)).hom =
      (Scheme.Modules.pullbackCompIsoId ht).inv.app (dualQuasicoherent F).obj ≫
        (Scheme.Modules.pullback sTau).map
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient
            T (dualQuasicoherent F).obj) := by
  subst heD
  have hO' : (Scheme.Modules.pullback (projectiveBundleIsoRelativeProj (dualQuasicoherent F)).hom).obj
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf T (dualQuasicoherent F).obj 1).obj =
      (schemeTautologicalO1 (dualQuasicoherent F)).obj :=
    (congrArg (Scheme.Modules.pullback (projectiveBundleIsoRelativeProj (dualQuasicoherent F)).hom).obj
      hG).trans hO.symm
  exact schemeQuotPullback_core s (projectiveBundleIsoRelativeProj (dualQuasicoherent F)).hom
    (projectiveBundleIsoRelativeProj (dualQuasicoherent F)).inv sTau
    ((gradedSymmetricAlgebra T).obj (dualQuasicoherent F)).obj.relativeProjToBase
    (Scheme.Modules.projectiveBundleπ (dualQuasicoherent F).obj)
    (projectiveBundleIsoRelativeProj_toBase (dualQuasicoherent F)) hs w h
    (Iso.inv_hom_id (projectiveBundleIsoRelativeProj (dualQuasicoherent F))) ht (dualQuasicoherent F).obj _ _
    hG
    (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient T
      (dualQuasicoherent F).obj)
    (schemeTautologicalO1 (dualQuasicoherent F)).obj hO (schemeDegreeOneQuotient F) hO'
    (schemeDegreeOneQuotient_universalQuotient F)

/-- Pulling the scheme degree-one quotient back along the Hironaka section `s`, then
transporting along the canonical identification of `s^*𝒪(1)` with `sTau^*𝒪(1)`, gives the
pullback of TauCeti's universal quotient along `sTau`. -/
@[blueprint "projectiveCompletionGraphSection_schemeQuot_pullback"]
theorem projectiveCompletionGraphSection_schemeQuot_pullback {T : Scheme.{u}}
    (F : FiniteLocallyFreeSheaf T)
    (q : (Scheme.Modules.pullback (𝟙 T)).obj (dualQuasicoherent F).obj ⟶
      (dualQuasicoherent
        ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))).obj)
    (hq : Epi q) :
    let ODual := dualQuasicoherent
      ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))
    let D := dualQuasicoherent F
    let πD := @Scheme.Modules.projectiveBundleπ T D.obj D.property
    let s : T ⟶ Scheme.Modules.projectiveBundle D.obj :=
      @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T ODual.obj ODual.property)
        (projectiveBundleπ_trivialDual_isIso T) ≫
        @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
          D.obj ODual.obj D.property ODual.property q hq
    let q₀ : D.obj ⟶ ODual.obj := (Scheme.Modules.pullbackId T).inv.app D.obj ≫ q
    let L : InvertibleSheaf T := ⟨ODual.obj, by
      have hobj : (InvertibleSheaf.dual (InvertibleSheaf.trivial T)).obj = ODual.obj := by
        simp only [ODual, dualQuasicoherent, InvertibleSheaf.dual_obj, SheafOfModules.dual]; rfl
      rw [← hobj]
      exact (InvertibleSheaf.dual (InvertibleSheaf.trivial T)).property⟩
    let sTau := @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient
      T D L q₀ (by
        have h1 : Epi ((Scheme.Modules.pullbackId T).inv.app D.obj) :=
          @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackId T).app D.obj))
        exact epi_comp' h1 hq)
    let eD := projectiveBundleIsoRelativeProj D
    ∀ (hs : s ≫ πD = 𝟙 T) (hs_eq : s = sTau ≫ eD.inv),
      let iso_mid : (Scheme.Modules.pullback eD.inv).obj (schemeTautologicalO1 D).obj ≅
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf
            T D.obj 1).obj :=
        (Scheme.Modules.pullback eD.inv).mapIso
            (eqToIso (InvertibleSheaf.pullback_obj_obj eD.hom
              ⟨((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1,
                ((gradedSymmetricAlgebra T).obj D).obj.isInvertible_relativeProjTwistingSheaf
                  (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩)) ≪≫
          (((Scheme.Modules.pullbackComp eD.inv eD.hom) ≪≫
            Scheme.Modules.pullbackCongr (Iso.inv_hom_id eD) ≪≫
              Scheme.Modules.pullbackId _).app _) ≪≫
          (eqToIso (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf_obj
            T D.obj 1)).symm
      let iso1 : (Scheme.Modules.pullback s).obj (schemeTautologicalO1 D).obj ≅
          (Scheme.Modules.pullback sTau).obj
            (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf
              T D.obj 1).obj :=
        (Scheme.Modules.pullbackCongr hs_eq).app _ ≪≫
          (Scheme.Modules.pullbackComp sTau eD.inv).symm.app _ ≪≫
            (Scheme.Modules.pullback sTau).mapIso iso_mid
      (((Scheme.Modules.pullbackId T).inv.app F.dual.obj ≫
            ((Scheme.Modules.pullbackComp s πD) ≪≫
              Scheme.Modules.pullbackCongr hs).inv.app F.dual.obj ≫
            (Scheme.Modules.pullback s).map (schemeDegreeOneQuotient F)) ≫ iso1.hom =
        (Scheme.Modules.pullbackCompIsoId
            (@TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient_projection T D L q₀ (by
                have h1 : Epi ((Scheme.Modules.pullbackId T).inv.app D.obj) :=
                  @IsIso.epi_of_iso _ _ _ _ _
                    (Iso.isIso_inv ((Scheme.Modules.pullbackId T).app D.obj))
                exact epi_comp' h1 hq))).inv.app D.obj ≫
          (Scheme.Modules.pullback sTau).map
            (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient
              T D.obj)) := by
  intro ODual D πD s q₀ L sTau eD hs hs_eq iso_mid iso1
  have w : s ≫ eD.hom = sTau := (Iso.eq_comp_inv eD).mp hs_eq
  have ht : sTau ≫ ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase = 𝟙 T :=
    @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionOfQuotient_projection
      T D L q₀ (by
        have h1 : Epi ((Scheme.Modules.pullbackId T).inv.app D.obj) :=
          @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackId T).app D.obj))
        exact epi_comp' h1 hq)
  have hO : (schemeTautologicalO1 D).obj = (Scheme.Modules.pullback eD.hom).obj
      (((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1) :=
    InvertibleSheaf.pullback_obj_obj eD.hom
      ⟨((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1,
        ((gradedSymmetricAlgebra T).obj D).obj.isInvertible_relativeProjTwistingSheaf
          (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩
  exact schemeQuotPullback_applied F eD rfl s sTau hs w hs_eq ht hO
    (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf_obj T D.obj 1)

end HodgeAtoms.Stack
