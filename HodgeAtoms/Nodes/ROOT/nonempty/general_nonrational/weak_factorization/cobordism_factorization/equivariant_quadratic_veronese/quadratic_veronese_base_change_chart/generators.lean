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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart.symmetric_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart.degree_one

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Transporting the Veronese unit along the degree-zero Veronese identification
gives the unit of the algebra. -/
private theorem quadraticVeroneseBaseChangeChart_veroneseOne_key {Y : Scheme}
    (Ay : GradedQuasicoherentAlgebra Y) (V : Y.Opens) (s : Γ(Y, V)) :
    Scheme.Modules.Hom.app (eqToHom (CommMon.veronese_X Ay.obj 2 0)) V
        (Scheme.Modules.Hom.app ((veroneseGradedAlgebra Ay 2).obj.toMon.one) V
          ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V)) s)) =
      Scheme.Modules.Hom.app (Ay.obj.toMon.one) V
        ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V)) s) := by
  exact (congrArg (fun ψ : (MonoidalCategory.tensorUnit Y.Modules ⟶ Ay.obj.X (2 * 0)) => Scheme.Modules.Hom.app ψ V ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V)) s)) (CommMon.veronese_one_comp_eqToHom _ _)).trans (congrArg (fun ψ : (MonoidalCategory.tensorUnit Y.Modules ⟶ Ay.obj.X (2 * 0)) => Scheme.Modules.Hom.app ψ V ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V)) s)) (Mon.veroneseOne_eq _ _))

/-- Scalar case of the graded Veronese square under pullback. -/
private theorem quadraticVeroneseBaseChangeChart_S2_scalar {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X) (Df : QuasicoherentSheaf Y)
    (hDf : (QuasicoherentSheaf.pullback f).obj D = Df)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
    (c : (Scheme.Modules.pullback f).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj) ≅ ((SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj))
    (hc : c.hom = ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj) ≫
      eqToHom (congrArg (fun M : Y.Modules => (SheafOfModules.symmetricPower Y.sheaf 2).obj M)
        ((QuasicoherentSheaf.pullback_obj_obj f D).symm.trans
          (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf))))
    (r : Γ(X, (U : X.Opens))) :
    ((CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom Df).hom (V : Y.Opens)).comp ((CommMon.gradedSectionsGradedHom ((pullbackGradedSymmetricAlgebraIso f ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ ≪≫ (gradedSymmetricAlgebra Y).mapIso (ObjectProperty.isoMk _ (eqToIso (QuasicoherentSheaf.pullback_obj_obj f ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) ≪≫ c)))).hom.hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) hVU)))
      (gradedSymmetricAlgebraSectionsEquiv
        ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ U.2
        (algebraMap Γ(X, (U : X.Opens))
          (SymmetricAlgebra Γ(X, (U : X.Opens))
            ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj
              ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj))) r)) =
    (((veroneseSectionMaps ((gradedSymmetricAlgebra Y).obj Df) 2).2 (V : Y.Opens)).comp ((TauCeti.GradedAlgebra.veroneseMap 2 ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫ eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj D) hVU))).comp ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 (U : X.Opens)))).comp
      (CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom D).hom (U : X.Opens))
      (gradedSymmetricAlgebraSectionsEquiv
        ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ U.2
        (algebraMap Γ(X, (U : X.Opens))
          (SymmetricAlgebra Γ(X, (U : X.Opens))
            ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj
              ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj))) r)) := by
  haveI hρ : ∀ r : Γ(X, (U : X.Opens)), ((Y.presheaf.map (homOfLE hVU).op).hom.comp
        (f.app (U : X.Opens)).hom) r = f.appLE (U : X.Opens) (V : Y.Opens) hVU r :=
    fun r => rfl
  rw [AlgEquiv.commutes]
  simp only [GradedRingHom.comp_apply,
    GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
    GradedQuasicoherentAlgebra.pullbackGradedSections_algebraMap,
    CommMon.gradedSectionsGradedHom_apply]
  rw [(CommMon.gradedSectionsMap _ _).commutes, (CommMon.gradedSectionsMap _ _).commutes,
    (CommMon.gradedSectionsMap _ _).commutes]
  -- RHS: transport the scalar through the Veronese section maps.
  conv_rhs => rw [DirectSum.algebraMap_apply]
  conv_rhs => rw [show ∀ x, ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 (U : X.Opens)) x =
      ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 (U : X.Opens)).toRingHom.toFun x from fun x => rfl]
  rw [veroneseSectionMaps_fst_of]
  conv_rhs => rw [show ∀ x, ((veroneseSectionMaps ((gradedSymmetricAlgebra Y).obj Df) 2).2 (V : Y.Opens)) x =
      ((veroneseSectionMaps ((gradedSymmetricAlgebra Y).obj Df) 2).2 (V : Y.Opens)).toRingHom.toFun x from fun x => rfl]
  have hsnd : ∀ (w : ↥(TauCeti.GradedAlgebra.veronese
          (((gradedSymmetricAlgebra Y).obj Df).obj.gradedSectionsGrading (V : Y.Opens)) 2))
      (hw : w ∈ TauCeti.GradedAlgebra.veroneseGrading
        (((gradedSymmetricAlgebra Y).obj Df).obj.gradedSectionsGrading (V : Y.Opens)) 2 0),
      ((veroneseSectionMaps ((gradedSymmetricAlgebra Y).obj Df) 2).2 (V : Y.Opens)).toRingHom.toFun w =
        DirectSum.of _ 0
          (Scheme.Modules.Hom.app (eqToHom (CommMon.veronese_X
            ((gradedSymmetricAlgebra Y).obj Df).obj 2 0).symm) (V : Y.Opens)
            ((w.1 : DirectSum ℕ fun n => Γ((((gradedSymmetricAlgebra Y).obj Df).obj).X n,
              (V : Y.Opens))) (2 * 0))) :=
    fun w hw => veroneseSectionMaps_snd_of _ _ _ _ ⟨w, hw⟩
  erw [hsnd _ ((TauCeti.GradedAlgebra.veroneseMap 2
      ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso
          (pullbackGradedSymmetricAlgebraIso f D ≪≫
            eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp
        (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
          ((gradedSymmetricAlgebra X).obj D) hVU))).map_mem
        (TauCeti.GradedAlgebra.mem_veroneseGrading.2
          (((gradedSymmetricAlgebra X).obj D).obj.of_mem_gradedSectionsGrading (2 * 0) _)))]
  have h0 : algebraMap Γ(X, (U : X.Opens))
        (DirectSum ℕ fun n => Γ(((gradedSymmetricAlgebra X).obj D).obj.X n, (U : X.Opens))) r =
      (DirectSum.of (fun n => Γ(((gradedSymmetricAlgebra X).obj D).obj.X n, (U : X.Opens))) (2 * 0)
        ((eqToHom (CommMon.veronese_X ((gradedSymmetricAlgebra X).obj D).obj 2 0)).app (U : X.Opens)
          (DirectSum.GAlgebra.toFun (A := fun n => Γ((veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2).obj.X n, (U : X.Opens))) r))) := by
    rw [DirectSum.algebraMap_apply]
    simp only [CommMon.gAlgebraSections_toFun]
    congr 1
    exact ((congrArg (fun ψ : (MonoidalCategory.tensorUnit X.Modules ⟶ ((gradedSymmetricAlgebra X).obj D).obj.X (2 * 0)) => Scheme.Modules.Hom.app ψ (U : X.Opens) ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (U : X.Opens))) r)) (CommMon.veronese_one_comp_eqToHom _ _)).trans (congrArg (fun ψ : (MonoidalCategory.tensorUnit X.Modules ⟶ ((gradedSymmetricAlgebra X).obj D).obj.X (2 * 0)) => Scheme.Modules.Hom.app ψ (U : X.Opens) ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (U : X.Opens))) r)) (Mon.veroneseOne_eq _ _))).symm
  erw [TauCeti.GradedAlgebra.coe_veroneseMap_apply]
  simp only [Subtype.coe_mk]
  erw [← h0]
  simp only [GradedRingHom.comp_apply,
    GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
    GradedQuasicoherentAlgebra.pullbackGradedSections_algebraMap,
    CommMon.gradedSectionsGradedHom_apply]
  erw [(CommMon.gradedSectionsMap _ _).commutes]
  simp only [DirectSum.algebraMap_apply, mul_zero, DirectSum.of_eq_same]
  congr 1
  simp only [CommMon.gAlgebraSections_toFun]
  have key := quadraticVeroneseBaseChangeChart_veroneseOne_key ((gradedSymmetricAlgebra Y).obj Df) (V : Y.Opens) (f.appLE (U : X.Opens) (V : Y.Opens) hVU r)
  have h2 := congrArg (Scheme.Modules.Hom.app (eqToHom
    (CommMon.veronese_X (((gradedSymmetricAlgebra Y).obj Df).obj) 2 0).symm)
      (V : Y.Opens)) key
  have hmerge : Scheme.Modules.Hom.app (eqToHom ((CommMon.veronese_X (((gradedSymmetricAlgebra Y).obj Df).obj) 2 0).trans (CommMon.veronese_X (((gradedSymmetricAlgebra Y).obj Df).obj) 2 0).symm)) (V : Y.Opens)
        (Scheme.Modules.Hom.app ((veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj Df) 2).obj.toMon.one) (V : Y.Opens)
          ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (V : Y.Opens))) (f.appLE (U : X.Opens) (V : Y.Opens) hVU r))) =
      Scheme.Modules.Hom.app (eqToHom (CommMon.veronese_X (((gradedSymmetricAlgebra Y).obj Df).obj) 2 0).symm) (V : Y.Opens)
        (Scheme.Modules.Hom.app (eqToHom (CommMon.veronese_X (((gradedSymmetricAlgebra Y).obj Df).obj) 2 0)) (V : Y.Opens)
          (Scheme.Modules.Hom.app ((veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj Df) 2).obj.toMon.one) (V : Y.Opens)
            ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (V : Y.Opens))) (f.appLE (U : X.Opens) (V : Y.Opens) hVU r)))) :=
    congrArg (fun ψ : ((((veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj Df) 2).obj.toMon.X 0)) ⟶ (((veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj Df) 2).obj.toMon.X 0))) => Scheme.Modules.Hom.app ψ (V : Y.Opens)
        (Scheme.Modules.Hom.app ((veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj Df) 2).obj.toMon.one) (V : Y.Opens)
          ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (V : Y.Opens))) (f.appLE (U : X.Opens) (V : Y.Opens) hVU r)))) (eqToHom_trans (CommMon.veronese_X (((gradedSymmetricAlgebra Y).obj Df).obj) 2 0) (CommMon.veronese_X (((gradedSymmetricAlgebra Y).obj Df).obj) 2 0).symm).symm
  have h3 : Scheme.Modules.Hom.app (eqToHom ((CommMon.veronese_X (((gradedSymmetricAlgebra Y).obj Df).obj) 2 0).trans (CommMon.veronese_X (((gradedSymmetricAlgebra Y).obj Df).obj) 2 0).symm)) (V : Y.Opens)
        (Scheme.Modules.Hom.app ((veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj Df) 2).obj.toMon.one) (V : Y.Opens)
          ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (V : Y.Opens))) (f.appLE (U : X.Opens) (V : Y.Opens) hVU r))) =
      Scheme.Modules.Hom.app ((veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj Df) 2).obj.toMon.one) (V : Y.Opens)
        ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (V : Y.Opens))) (f.appLE (U : X.Opens) (V : Y.Opens) hVU r)) :=
    quadraticVeroneseBaseChangeChart_eqToHom_app_eq (V : Y.Opens) ((CommMon.veronese_X (((gradedSymmetricAlgebra Y).obj Df).obj) 2 0).trans (CommMon.veronese_X (((gradedSymmetricAlgebra Y).obj Df).obj) 2 0).symm) (Eq.refl _) _
  exact h3.symm.trans (hmerge.trans h2)

/-- Generator case of the graded Veronese square under pullback. -/
private theorem quadraticVeroneseBaseChangeChart_S2_generator {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X) (Df : QuasicoherentSheaf Y)
    (hDf : (QuasicoherentSheaf.pullback f).obj D = Df)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
    (c : (Scheme.Modules.pullback f).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj) ≅ ((SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj))
    (hc : c.hom = ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj) ≫
      eqToHom (congrArg (fun M : Y.Modules => (SheafOfModules.symmetricPower Y.sheaf 2).obj M)
        ((QuasicoherentSheaf.pullback_obj_obj f D).symm.trans
          (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf))))
    (s : Γ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, (U : X.Opens))) :
    ((CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom Df).hom (V : Y.Opens)).comp ((CommMon.gradedSectionsGradedHom ((pullbackGradedSymmetricAlgebraIso f ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ ≪≫ (gradedSymmetricAlgebra Y).mapIso (ObjectProperty.isoMk _ (eqToIso (QuasicoherentSheaf.pullback_obj_obj f ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) ≪≫ c)))).hom.hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) hVU)))
      (gradedSymmetricAlgebraSectionsEquiv
        ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ U.2
        (SymmetricAlgebra.ι Γ(X, (U : X.Opens))
          ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj
            ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)) s)) =
    (((veroneseSectionMaps ((gradedSymmetricAlgebra Y).obj Df) 2).2 (V : Y.Opens)).comp ((TauCeti.GradedAlgebra.veroneseMap 2 ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫ eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj D) hVU))).comp ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 (U : X.Opens)))).comp
      (CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom D).hom (U : X.Opens))
      (gradedSymmetricAlgebraSectionsEquiv
        ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ U.2
        (SymmetricAlgebra.ι Γ(X, (U : X.Opens))
          ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj
            ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)) s)) := by
  obtain ⟨hD, hDeq, -⟩ := quadraticVeroneseAlgebraHom_eq_lift_eqToHom D
  obtain ⟨hDf', hDfeq, -⟩ := quadraticVeroneseAlgebraHom_eq_lift_eqToHom Df
  have hι : ∀ {T : Scheme} (G : QuasicoherentSheaf T) (W : T.affineOpens)
      (s : Γ(G.obj, (W : T.Opens))),
      gradedSymmetricAlgebraSectionsEquiv G W.2
          (SymmetricAlgebra.ι Γ(T, (W : T.Opens))
            ((Scheme.Modules.sectionsFunctor (W : T.Opens)).obj G.obj) s) =
        DirectSum.of _ 1 ((gradedSymmetricAlgebraXOneIso G).inv.app (W : T.Opens) s) := by
    intro T G W s
    rw [← Stack.gradedSymmetricAlgebraSectionsEquiv_symm_of_one G W s]
    exact (gradedSymmetricAlgebraSectionsEquiv G W.2).apply_symm_apply _
  have hPgen : ∀ {T S : Scheme} (g : S ⟶ T) {A : GradedQuasicoherentAlgebra T}
      {A' : GradedQuasicoherentAlgebra S}
      (t : (GradedQuasicoherentAlgebra.pullback g).obj A ≅ A')
      (W : T.affineOpens) (W' : S.affineOpens) (hW' : (W' : S.Opens) ≤ g ⁻¹ᵁ (W : T.Opens))
      (n : ℕ) (y : Γ(A.obj.X n, (W : T.Opens))),
      ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso t).hom (W' : S.Opens)).comp
          (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom g A hW'))
        (DirectSum.of _ n y) =
        DirectSum.of _ n
          ((((ObjectProperty.ι _).mapIso t).hom.hom.hom n).app (W' : S.Opens)
            ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A n).symm).app
              (W' : S.Opens)
              (g.pullbackSectionsLE (A.obj.X n) (W : T.Opens) (W' : S.Opens) hW' y))) := by
    intro T S g A A' t W W' hW' n y
    simp only [GradedRingHom.comp_apply,
      GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
      GradedQuasicoherentAlgebra.pullbackGradedSections_of,
      CommMon.gradedSectionsGradedHom_apply]
    exact CommMon.gradedSectionsMap_of _ _ _ _
  erw [hι]
  have hL : ((CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom Df).hom (V : Y.Opens)).comp ((CommMon.gradedSectionsGradedHom ((pullbackGradedSymmetricAlgebraIso f ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ ≪≫ (gradedSymmetricAlgebra Y).mapIso (ObjectProperty.isoMk _ (eqToIso (QuasicoherentSheaf.pullback_obj_obj f ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) ≪≫ c)))).hom.hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) hVU)))
      (DirectSum.of _ 1 ((gradedSymmetricAlgebraXOneIso
        ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩).inv.app
          (U : X.Opens) s)) =
      DirectSum.of _ 1
        (Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
            (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj Df) 2) 1)) (V : Y.Opens)
          (Scheme.Modules.Hom.app (eqToHom hDf') (V : Y.Opens)
            (c.hom.app (V : Y.Opens)
              (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
                (U : X.Opens) (V : Y.Opens) hVU s)))) := by
    simp only [GradedRingHom.comp_apply,
      GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
      GradedQuasicoherentAlgebra.pullbackGradedSections_of,
      CommMon.gradedSectionsGradedHom_apply]
    erw [CommMon.gradedSectionsMap_of]
    erw [quadraticVeroneseBaseChangeChart_pullback_degreeOne f
      ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩
      ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj, inferInstance⟩ c U V hVU s]
    erw [CommMon.gradedSectionsMap_of]
    congr 1
    exact quadraticVeroneseBaseChangeChart_veroneseHom_one_app Df hDf' hDfeq (V : Y.Opens) _
  have hR2 : (((veroneseSectionMaps ((gradedSymmetricAlgebra Y).obj Df) 2).2 (V : Y.Opens)).comp ((TauCeti.GradedAlgebra.veroneseMap 2 ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫ eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj D) hVU))).comp ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 (U : X.Opens)))).comp
      (CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom D).hom (U : X.Opens))
      (DirectSum.of _ 1 ((gradedSymmetricAlgebraXOneIso
        ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩).inv.app
          (U : X.Opens) s)) =
      DirectSum.of _ 1
        (Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
            (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj Df) 2) 1)) (V : Y.Opens)
          (Scheme.Modules.Hom.app (eqToHom hDf') (V : Y.Opens)
            (c.hom.app (V : Y.Opens)
              (f.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj)
                (U : X.Opens) (V : Y.Opens) hVU s)))) := by
    simp only [GradedRingHom.comp_apply]
    rw [CommMon.gradedSectionsGradedHom_apply, CommMon.gradedSectionsMap_of]
    have hstep1 : Scheme.Modules.Hom.app ((quadraticVeroneseAlgebraHom D).hom.hom.hom 1) (U : X.Opens)
        ((gradedSymmetricAlgebraXOneIso
          ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩).inv.app
            (U : X.Opens) s) =
        Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
            (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2) 1)) (U : X.Opens)
          (Scheme.Modules.Hom.app (eqToHom hD) (U : X.Opens) s) :=
      quadraticVeroneseBaseChangeChart_veroneseHom_one_app D hD hDeq (U : X.Opens) s
    rw [hstep1]
    conv_lhs => rw [show ∀ x, ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 (U : X.Opens)) x =
        ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 (U : X.Opens)).toRingHom.toFun x from fun x => rfl]
    rw [veroneseSectionMaps_fst_of]
    have hPA : ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso
            (pullbackGradedSymmetricAlgebraIso f D ≪≫
              eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp
          (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
            ((gradedSymmetricAlgebra X).obj D) hVU))
        (DirectSum.of _ (2 * 1)
          ((eqToHom (CommMon.veronese_X ((gradedSymmetricAlgebra X).obj D).obj 2 1)).app
            (U : X.Opens)
            (Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
                (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2) 1))
              (U : X.Opens) (Scheme.Modules.Hom.app (eqToHom hD) (U : X.Opens) s)))) =
        DirectSum.of _ 2
          ((((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫
              eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom.hom.hom 2).app
            (V : Y.Opens)
            ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
                ((gradedSymmetricAlgebra X).obj D) 2).symm).app (V : Y.Opens)
              (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj D).obj.X 2)
                (U : X.Opens) (V : Y.Opens) hVU
                ((eqToHom (gradedSymmetricAlgebra_obj_obj_X D 2).symm).app
                  (U : X.Opens) s)))) := by
      have hu : Scheme.Modules.Hom.app (eqToHom (CommMon.veronese_X ((gradedSymmetricAlgebra X).obj D).obj 2 1)) (U : X.Opens)
            (Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
                (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2) 1)) (U : X.Opens)
              (Scheme.Modules.Hom.app (eqToHom hD) (U : X.Opens) s)) =
          Scheme.Modules.Hom.app (eqToHom (gradedSymmetricAlgebra_obj_obj_X D 2).symm) (U : X.Opens) s := by
        erw [quadraticVeroneseBaseChangeChart_eqToHom_app_merge2 hD
              (GradedQuasicoherentAlgebra.degree_obj_obj
                (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2) 1) (U : X.Opens) s,
            quadraticVeroneseBaseChangeChart_eqToHom_app_merge2 _
              (CommMon.veronese_X ((gradedSymmetricAlgebra X).obj D).obj 2 1) (U : X.Opens) s]
      rw [hu]
      exact hPgen f (pullbackGradedSymmetricAlgebraIso f D ≪≫
        eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf)) U V hVU 2 _
    have hz' : ((TauCeti.GradedAlgebra.veroneseMap 2
          ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso
              (pullbackGradedSymmetricAlgebraIso f D ≪≫
                eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp
            (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
              ((gradedSymmetricAlgebra X).obj D) hVU)))
        ⟨DirectSum.of _ (2 * 1)
          ((eqToHom (CommMon.veronese_X ((gradedSymmetricAlgebra X).obj D).obj 2 1)).app
            (U : X.Opens)
            (Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
                (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2) 1))
              (U : X.Opens) (Scheme.Modules.Hom.app (eqToHom hD) (U : X.Opens) s))),
          TauCeti.GradedAlgebra.mem_veronese_of_mem
            (((gradedSymmetricAlgebra X).obj D).obj.of_mem_gradedSectionsGrading (2 * 1) _)⟩).1 =
        DirectSum.of _ 2
          ((((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫
              eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom.hom.hom 2).app
            (V : Y.Opens)
            ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
                ((gradedSymmetricAlgebra X).obj D) 2).symm).app (V : Y.Opens)
              (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj D).obj.X 2)
                (U : X.Opens) (V : Y.Opens) hVU
                ((eqToHom (gradedSymmetricAlgebra_obj_obj_X D 2).symm).app
                  (U : X.Opens) s)))) :=
      (TauCeti.GradedAlgebra.coe_veroneseMap_apply 2 _ _).trans hPA
    conv_lhs => rw [show ∀ x, ((veroneseSectionMaps ((gradedSymmetricAlgebra Y).obj Df) 2).2 (V : Y.Opens)) x =
        ((veroneseSectionMaps ((gradedSymmetricAlgebra Y).obj Df) 2).2 (V : Y.Opens)).toRingHom.toFun x from fun x => rfl]
    have hsnd2 : ∀ (w : ↥(TauCeti.GradedAlgebra.veronese
            (((gradedSymmetricAlgebra Y).obj Df).obj.gradedSectionsGrading (V : Y.Opens)) 2))
        (hw : w ∈ TauCeti.GradedAlgebra.veroneseGrading
          (((gradedSymmetricAlgebra Y).obj Df).obj.gradedSectionsGrading (V : Y.Opens)) 2 1),
        ((veroneseSectionMaps ((gradedSymmetricAlgebra Y).obj Df) 2).2 (V : Y.Opens)).toRingHom.toFun w =
          DirectSum.of _ 1
            (Scheme.Modules.Hom.app (eqToHom (CommMon.veronese_X
              ((gradedSymmetricAlgebra Y).obj Df).obj 2 1).symm) (V : Y.Opens)
              ((w.1 : DirectSum ℕ fun n => Γ((((gradedSymmetricAlgebra Y).obj Df).obj).X n,
                (V : Y.Opens))) (2 * 1))) :=
      fun w hw => veroneseSectionMaps_snd_of _ _ _ _ ⟨w, hw⟩
    erw [hsnd2 _ ((TauCeti.GradedAlgebra.veroneseMap 2
        ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso
            (pullbackGradedSymmetricAlgebraIso f D ≪≫
              eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp
          (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
            ((gradedSymmetricAlgebra X).obj D) hVU))).map_mem
        (TauCeti.GradedAlgebra.mem_veroneseGrading.2
          (((gradedSymmetricAlgebra X).obj D).obj.of_mem_gradedSectionsGrading (2 * 1) _)))]
    erw [hz']
    simp only [mul_one, DirectSum.of_eq_same]
    congr 1
    rw [quadraticVeroneseBaseChangeChart_H1 f D Df hDf U V hVU c hc s]
    erw [quadraticVeroneseBaseChangeChart_eqToHom_app_merge2
          (gradedSymmetricAlgebra_obj_obj_X Df 2).symm
          (CommMon.veronese_X ((gradedSymmetricAlgebra Y).obj Df).obj 2 1).symm (V : Y.Opens),
        quadraticVeroneseBaseChangeChart_eqToHom_app_merge2 hDf'
          (GradedQuasicoherentAlgebra.degree_obj_obj
            (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj Df) 2) 1) (V : Y.Opens)]
    exact quadraticVeroneseBaseChangeChart_eqToHom_app_eq (V : Y.Opens) _ _ _
  rw [hL, hR2]

/-- The graded square intertwining the Veronese algebra maps under pullback, for
the canonical symmetric-power comparison. -/
theorem quadraticVeroneseBaseChangeChart_S2 {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X) (Df : QuasicoherentSheaf Y)
    (hDf : (QuasicoherentSheaf.pullback f).obj D = Df)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
    (c : (Scheme.Modules.pullback f).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj D.obj) ≅ ((SheafOfModules.symmetricPower Y.sheaf 2).obj Df.obj))
    (hc : c.hom = ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj) ≫
      eqToHom (congrArg (fun M : Y.Modules => (SheafOfModules.symmetricPower Y.sheaf 2).obj M)
        ((QuasicoherentSheaf.pullback_obj_obj f D).symm.trans
          (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf)))) :
    (CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom Df).hom (V : Y.Opens)).comp ((CommMon.gradedSectionsGradedHom ((pullbackGradedSymmetricAlgebraIso f ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ ≪≫ (gradedSymmetricAlgebra Y).mapIso (ObjectProperty.isoMk _ (eqToIso (QuasicoherentSheaf.pullback_obj_obj f ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) ≪≫ c)))).hom.hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) hVU)) =
      (((veroneseSectionMaps ((gradedSymmetricAlgebra Y).obj Df) 2).2 (V : Y.Opens)).comp ((TauCeti.GradedAlgebra.veroneseMap 2 ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫ eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj D) hVU))).comp ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 (U : X.Opens)))).comp
        (CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom D).hom (U : X.Opens)) := by
  obtain ⟨hD, hDeq, -⟩ := quadraticVeroneseAlgebraHom_eq_lift_eqToHom D
  obtain ⟨hDf', hDfeq, -⟩ := quadraticVeroneseAlgebraHom_eq_lift_eqToHom Df
  have hring : ((CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom Df).hom (V : Y.Opens)).comp ((CommMon.gradedSectionsGradedHom ((pullbackGradedSymmetricAlgebraIso f ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ ≪≫ (gradedSymmetricAlgebra Y).mapIso (ObjectProperty.isoMk _ (eqToIso (QuasicoherentSheaf.pullback_obj_obj f ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) ≪≫ c)))).hom.hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩) hVU))).toRingHom.comp
        (gradedSymmetricAlgebraSectionsEquiv
          ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ U.2).toRingHom =
      ((((veroneseSectionMaps ((gradedSymmetricAlgebra Y).obj Df) 2).2 (V : Y.Opens)).comp ((TauCeti.GradedAlgebra.veroneseMap 2 ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫ eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj D) hVU))).comp ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 (U : X.Opens)))).comp
        (CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom D).hom (U : X.Opens))).toRingHom.comp
        (gradedSymmetricAlgebraSectionsEquiv
          ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ U.2).toRingHom := by
    refine SymmetricAlgebra.ringHom_ext (RingHom.ext fun r => ?_) fun s => ?_
    · exact quadraticVeroneseBaseChangeChart_S2_scalar f D Df hDf U V hVU c hc r
    · exact quadraticVeroneseBaseChangeChart_S2_generator f D Df hDf U V hVU c hc s
  refine GradedRingHom.ext fun b => ?_
  have hb := DFunLike.congr_fun hring
    ((gradedSymmetricAlgebraSectionsEquiv
      ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩ U.2).symm b)
  simpa only [RingHom.comp_apply, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, GradedRingHom.coe_toRingHom, AlgEquiv.apply_symm_apply] using hb

end HodgeAtoms
