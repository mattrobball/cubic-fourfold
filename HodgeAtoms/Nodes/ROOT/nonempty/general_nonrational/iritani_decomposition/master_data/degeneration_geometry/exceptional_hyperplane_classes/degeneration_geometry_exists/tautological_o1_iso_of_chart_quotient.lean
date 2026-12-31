module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_relProj_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_sym_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_pullback_ext
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.hom_ext_of_pullback_eq_on_cover
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.AlgebraicGeometry.Gluing

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- If `e : Y ≅ ℙ(D)` is an isomorphism over `T` compatible with `πY : Y ⟶ T`, and `L` is an
invertible sheaf on `Y` equipped with an epimorphism `q : πY^* D ⟶ L` whose restriction to every
affine projective chart over `U ⊆ T` identifies `L` with `𝒪(1)` and sends pulled-back sections of
`D` to the degree-one evaluation sections of `𝒪(1)`, then `e^* 𝒪_{ℙ(D)}(1) ≅ L`. -/
@[blueprint "tautological_o1_iso_of_chart_quotient"]
theorem tautologicalO1_iso_of_chart_quotient
    {T Y : Scheme.{u}} (D : QuasicoherentSheaf T)
    (πY : Y ⟶ T)
    (e : Y ≅ @Scheme.Modules.projectiveBundle T D.obj D.property)
    (he : e.hom ≫ @Scheme.Modules.projectiveBundleπ T D.obj D.property = πY)
    (L : InvertibleSheaf Y)
    (q : (Scheme.Modules.pullback πY).obj D.obj ⟶ L.obj)
    (hq_epi : Epi q)
    (hq_charts :
      let F : T.Modules := D.obj
      letI := D.property
      ∀ U : T.affineOpens,
        let f := colimit.ι (projectiveBundleGluingData F).functor U ≫ e.inv
        ∃ (h : ⊤ ≤ f ⁻¹ᵁ (πY ⁻¹ᵁ U.1))
          (eU : (Scheme.Modules.pullback f).obj L.obj ≅
            Proj.twistingSheaf (SymmetricAlgebra.grading Γ(T, U) Γ(F, U)) 1),
          ∀ m : Γ(F, U),
            eU.hom.app ⊤ (f.pullbackSectionsLE L.obj (πY ⁻¹ᵁ U.1) ⊤ h
              (q.app (πY ⁻¹ᵁ U.1) (πY.pullbackSections F U.1 m))) =
                Proj.toTwistingSheaf _ (j := 1) rfl ⊤
                  ⟨SymmetricAlgebra.ι Γ(T, U) Γ(F, U) m, by
                    simp [SymmetricAlgebra.grading]⟩) :
    Nonempty ((InvertibleSheaf.pullback e.hom).obj (HodgeAtoms.Stack.schemeTautologicalO1 D) ≅ L) := by
  let F : T.Modules := D.obj
  letI := D.property
  let πP := @Scheme.Modules.projectiveBundleπ T F D.property
  let O1 := schemeTautologicalO1 D
  let q₀ := schemeQuasicoherentDegreeOneQuotient D
  let qCan : (Scheme.Modules.pullback πY).obj F ⟶
      ((InvertibleSheaf.pullback e.hom).obj O1).obj :=
    (Scheme.Modules.pullbackCongr he).inv.app F ≫
      (Scheme.Modules.pullbackComp e.hom πP).inv.app F ≫
      (Scheme.Modules.pullback e.hom).map q₀ ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj e.hom O1).symm
  have hqCan : Epi qCan := by
    have : Epi q₀ := schemeTautologicalQuotient_epi D
    refine epi_comp' ?_ (epi_comp' ?_ (epi_comp' ?_ ?_))
    · have : IsIso ((Scheme.Modules.pullbackCongr he).inv.app F) :=
        inferInstanceAs (IsIso (((Scheme.Modules.pullbackCongr he).app F).inv))
      infer_instance
    · have : IsIso ((Scheme.Modules.pullbackComp e.hom πP).inv.app F) :=
        inferInstanceAs (IsIso (((Scheme.Modules.pullbackComp e.hom πP).app F).inv))
      infer_instance
    · exact schemeModulesPullback_map_epi e.hom q₀
    · infer_instance
  have hker : ∀ {W : Y.Modules} (φ : W ⟶ (Scheme.Modules.pullback πY).obj F),
      φ ≫ qCan = 0 ↔ φ ≫ q = 0 := by
    intro W φ
    constructor
    · intro hφ
      apply HodgeAtoms.hom_ext_of_pullback_eq_on_cover (φ ≫ q) 0
      intro y
      obtain ⟨U, xi, hxi⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
        (F := (projectiveBundleGluingData F).functor) (e.hom y)
      let U' : T.affineOpens := U
      let xi' : (projectiveBundleGluingData F).functor.obj U' := xi
      have hxi' : colimit.ι (projectiveBundleGluingData F).functor U' xi' = e.hom y := hxi
      obtain ⟨hU, eU, hformula⟩ := hq_charts U'
      obtain ⟨cU, hcU⟩ := tautologicalO1_chart_canonical D πY e he U' hU
      let fU : (projectiveBundleGluingData F).functor.obj U' ⟶ Y :=
        colimit.ι (projectiveBundleGluingData F).functor U' ≫ e.inv
      haveI hι : IsOpenImmersion (colimit.ι (projectiveBundleGluingData F).functor U') :=
        inferInstance
      haveI : IsIso e.inv := Iso.isIso_inv e
      haveI : IsOpenImmersion e.inv := IsOpenImmersion.of_isIso e.inv
      haveI : IsOpenImmersion fU := IsOpenImmersion.comp _ _
      have hceq : (Scheme.Modules.pullback fU).map qCan ≫ cU.hom =
          (Scheme.Modules.pullback fU).map q ≫ eU.hom := by
        apply tautologicalO1_pullback_ext D πY fU U' hU
        intro m
        have hleft : (Scheme.Modules.Hom.app
            ((Scheme.Modules.pullback fU).map qCan ≫ cU.hom) ⊤)
            (fU.pullbackSectionsLE ((Scheme.Modules.pullback πY).obj F) (πY ⁻¹ᵁ U'.1) ⊤ hU
              (πY.pullbackSections F U'.1 m)) =
            Proj.toTwistingSheaf (SymmetricAlgebra.grading Γ(T, U'.1) Γ(F, U'.1))
              (j := 1) rfl ⊤
              ⟨SymmetricAlgebra.ι Γ(T, U'.1) Γ(F, U'.1) m, by
                simp [SymmetricAlgebra.grading]⟩ := by
          simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
          exact hcU m
        have hright : (Scheme.Modules.Hom.app
            ((Scheme.Modules.pullback fU).map q ≫ eU.hom) ⊤)
            (fU.pullbackSectionsLE ((Scheme.Modules.pullback πY).obj F) (πY ⁻¹ᵁ U'.1) ⊤ hU
              (πY.pullbackSections F U'.1 m)) =
            Proj.toTwistingSheaf (SymmetricAlgebra.grading Γ(T, U'.1) Γ(F, U'.1))
              (j := 1) rfl ⊤
              ⟨SymmetricAlgebra.ι Γ(T, U'.1) Γ(F, U'.1) m, by
                simp [SymmetricAlgebra.grading]⟩ := by
          simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
          rw [Scheme.Hom.pullbackSectionsLE_naturality fU ((Scheme.Modules.pullback πY).obj F)
            (πY ⁻¹ᵁ U'.1) ⊤ hU q (πY.pullbackSections F U'.1 m)]
          exact hformula m
        exact hleft.trans hright.symm
      have hq_eq : (Scheme.Modules.pullback fU).map q =
          (Scheme.Modules.pullback fU).map qCan ≫ cU.hom ≫ eU.inv := by
        calc
          (Scheme.Modules.pullback fU).map q
              = ((Scheme.Modules.pullback fU).map q ≫ eU.hom) ≫ eU.inv := by
                rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = ((Scheme.Modules.pullback fU).map qCan ≫ cU.hom) ≫ eU.inv := by
                rw [← hceq]
          _ = (Scheme.Modules.pullback fU).map qCan ≫ cU.hom ≫ eU.inv :=
                Category.assoc _ _ _
      have hzero : (Scheme.Modules.pullback fU).map (φ ≫ q) = 0 := by
        calc
          (Scheme.Modules.pullback fU).map (φ ≫ q)
              = (Scheme.Modules.pullback fU).map φ ≫
                  (Scheme.Modules.pullback fU).map q :=
                    (Scheme.Modules.pullback fU).map_comp φ q
          _ = (Scheme.Modules.pullback fU).map φ ≫
                ((Scheme.Modules.pullback fU).map qCan ≫ cU.hom ≫ eU.inv) := by rw [hq_eq]
          _ = ((Scheme.Modules.pullback fU).map φ ≫
                (Scheme.Modules.pullback fU).map qCan) ≫ cU.hom ≫ eU.inv := by
                  simp only [Category.assoc]
          _ = (Scheme.Modules.pullback fU).map (φ ≫ qCan) ≫ cU.hom ≫ eU.inv := by
                  rw [← (Scheme.Modules.pullback fU).map_comp φ qCan]
          _ = 0 := by rw [hφ]; simp
      refine ⟨(projectiveBundleGluingData F).functor.obj U', fU, inferInstance, ?_, ?_⟩
      · refine ⟨xi', ?_⟩
        change e.inv ((colimit.ι (projectiveBundleGluingData F).functor U') xi') = y
        rw [hxi']
        simpa [Scheme.Hom.comp_apply] using
          congrArg (fun ψ : Y ⟶ Y => ψ y) (Iso.hom_inv_id e)
      · simpa using hzero
    · intro hφ
      apply HodgeAtoms.hom_ext_of_pullback_eq_on_cover (φ ≫ qCan) 0
      intro y
      obtain ⟨U, xi, hxi⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
        (F := (projectiveBundleGluingData F).functor) (e.hom y)
      let U' : T.affineOpens := U
      let xi' : (projectiveBundleGluingData F).functor.obj U' := xi
      have hxi' : colimit.ι (projectiveBundleGluingData F).functor U' xi' = e.hom y := hxi
      obtain ⟨hU, eU, hformula⟩ := hq_charts U'
      obtain ⟨cU, hcU⟩ := tautologicalO1_chart_canonical D πY e he U' hU
      let fU : (projectiveBundleGluingData F).functor.obj U' ⟶ Y :=
        colimit.ι (projectiveBundleGluingData F).functor U' ≫ e.inv
      haveI hι : IsOpenImmersion (colimit.ι (projectiveBundleGluingData F).functor U') :=
        inferInstance
      haveI : IsIso e.inv := Iso.isIso_inv e
      haveI : IsOpenImmersion e.inv := IsOpenImmersion.of_isIso e.inv
      haveI : IsOpenImmersion fU := IsOpenImmersion.comp _ _
      have hceq : (Scheme.Modules.pullback fU).map qCan ≫ cU.hom =
          (Scheme.Modules.pullback fU).map q ≫ eU.hom := by
        apply tautologicalO1_pullback_ext D πY fU U' hU
        intro m
        have hleft : (Scheme.Modules.Hom.app
            ((Scheme.Modules.pullback fU).map qCan ≫ cU.hom) ⊤)
            (fU.pullbackSectionsLE ((Scheme.Modules.pullback πY).obj F) (πY ⁻¹ᵁ U'.1) ⊤ hU
              (πY.pullbackSections F U'.1 m)) =
            Proj.toTwistingSheaf (SymmetricAlgebra.grading Γ(T, U'.1) Γ(F, U'.1))
              (j := 1) rfl ⊤
              ⟨SymmetricAlgebra.ι Γ(T, U'.1) Γ(F, U'.1) m, by
                simp [SymmetricAlgebra.grading]⟩ := by
          simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
          exact hcU m
        have hright : (Scheme.Modules.Hom.app
            ((Scheme.Modules.pullback fU).map q ≫ eU.hom) ⊤)
            (fU.pullbackSectionsLE ((Scheme.Modules.pullback πY).obj F) (πY ⁻¹ᵁ U'.1) ⊤ hU
              (πY.pullbackSections F U'.1 m)) =
            Proj.toTwistingSheaf (SymmetricAlgebra.grading Γ(T, U'.1) Γ(F, U'.1))
              (j := 1) rfl ⊤
              ⟨SymmetricAlgebra.ι Γ(T, U'.1) Γ(F, U'.1) m, by
                simp [SymmetricAlgebra.grading]⟩ := by
          simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
          rw [Scheme.Hom.pullbackSectionsLE_naturality fU ((Scheme.Modules.pullback πY).obj F)
            (πY ⁻¹ᵁ U'.1) ⊤ hU q (πY.pullbackSections F U'.1 m)]
          exact hformula m
        exact hleft.trans hright.symm
      have hqCan_eq : (Scheme.Modules.pullback fU).map qCan =
          (Scheme.Modules.pullback fU).map q ≫ eU.hom ≫ cU.inv := by
        calc
          (Scheme.Modules.pullback fU).map qCan
              = ((Scheme.Modules.pullback fU).map qCan ≫ cU.hom) ≫ cU.inv := by
                rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = ((Scheme.Modules.pullback fU).map q ≫ eU.hom) ≫ cU.inv := by rw [hceq]
          _ = (Scheme.Modules.pullback fU).map q ≫ eU.hom ≫ cU.inv :=
                Category.assoc _ _ _
      have hzero : (Scheme.Modules.pullback fU).map (φ ≫ qCan) = 0 := by
        calc
          (Scheme.Modules.pullback fU).map (φ ≫ qCan)
              = (Scheme.Modules.pullback fU).map φ ≫
                  (Scheme.Modules.pullback fU).map qCan :=
                    (Scheme.Modules.pullback fU).map_comp φ qCan
          _ = (Scheme.Modules.pullback fU).map φ ≫
                ((Scheme.Modules.pullback fU).map q ≫ eU.hom ≫ cU.inv) := by rw [hqCan_eq]
          _ = ((Scheme.Modules.pullback fU).map φ ≫
                (Scheme.Modules.pullback fU).map q) ≫ eU.hom ≫ cU.inv := by
                  simp only [Category.assoc]
          _ = (Scheme.Modules.pullback fU).map (φ ≫ q) ≫ eU.hom ≫ cU.inv := by
                  rw [← (Scheme.Modules.pullback fU).map_comp φ q]
          _ = 0 := by rw [hφ]; simp
      refine ⟨(projectiveBundleGluingData F).functor.obj U', fU, inferInstance, ?_, ?_⟩
      · refine ⟨xi', ?_⟩
        change e.inv ((colimit.ι (projectiveBundleGluingData F).functor U') xi') = y
        rw [hxi']
        simpa [Scheme.Hom.comp_apply] using
          congrArg (fun ψ : Y ⟶ Y => ψ y) (Iso.hom_inv_id e)
      · simpa using hzero
  have hcq : kernel.ι qCan ≫ q = 0 := (hker (kernel.ι qCan)).1 (kernel.condition qCan)
  have hqc : kernel.ι q ≫ qCan = 0 := (hker (kernel.ι q)).2 (kernel.condition q)
  let θ : ((InvertibleSheaf.pullback e.hom).obj O1).obj ≅ L.obj :=
    { hom := Abelian.epiDesc qCan q hcq
      inv := Abelian.epiDesc q qCan hqc
      hom_inv_id := by
        rw [← cancel_epi qCan, Abelian.comp_epiDesc_assoc, Abelian.comp_epiDesc,
          Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi q, Abelian.comp_epiDesc_assoc, Abelian.comp_epiDesc,
          Category.comp_id] }
  exact ⟨ObjectProperty.isoMk (SheafOfModules.isInvertible Y) θ⟩

end HodgeAtoms
