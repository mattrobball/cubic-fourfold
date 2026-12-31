module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
import TauCeti.AlgebraicGeometry.RelativeProj.Map
import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Veronese
import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart_aux
import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
import TauCeti.Algebra.Category.ModuleCat.Presheaf.SymmetricPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart.sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart.degree_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart.symmetric_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart.generators

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Naturality of the chart Veronese isomorphism for a graded sections map
between two graded quasicoherent algebras on different schemes. -/
private theorem quadraticVeroneseBaseChangeChart_S1_generic {X Y : Scheme}
    {A : GradedQuasicoherentAlgebra X} {A' : GradedQuasicoherentAlgebra Y}
    (U : X.AffineZariskiSite) (V : Y.AffineZariskiSite)
    (P : A.obj.gradedSectionsGrading U.toOpens →+*ᵍ
      A'.obj.gradedSectionsGrading V.toOpens)
    (hP : HomogeneousIdeal.irrelevant (A'.obj.gradedSectionsGrading V.toOpens) ≤
      (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U.toOpens)).map P)
    (hPV : HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra A' 2).obj.gradedSectionsGrading V.toOpens) ≤
      (HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra A 2).obj.gradedSectionsGrading U.toOpens)).map
        (((veroneseSectionMaps A' 2).2 V.toOpens).comp
          ((TauCeti.GradedAlgebra.veroneseMap 2 P).comp
            ((veroneseSectionMaps A 2).1 U.toOpens)))) :
    Proj.map (((veroneseSectionMaps A' 2).2 V.toOpens).comp
        ((TauCeti.GradedAlgebra.veroneseMap 2 P).comp
          ((veroneseSectionMaps A 2).1 U.toOpens))) hPV ≫
        (relativeProjVeroneseChartIso A 2 U).hom =
      (relativeProjVeroneseChartIso A' 2 V).hom ≫ Proj.map P hP := by
  have hsect :
      ((((veroneseSectionMaps A' 2).2 V.toOpens).comp
          ((TauCeti.GradedAlgebra.veroneseMap 2 P).comp
            ((veroneseSectionMaps A 2).1 U.toOpens))).comp
        ((veroneseSectionMaps A 2).2 U.toOpens)) =
      ((veroneseSectionMaps A' 2).2 V.toOpens).comp
        (TauCeti.GradedAlgebra.veroneseMap 2 P) := by
    apply GradedRingHom.ext
    intro x
    simp only [GradedRingHom.comp_apply]
    have hinv := (veroneseSectionMaps_inverse A 2 U.toOpens).2 x
    simp only [RingHom.toFun_eq_coe] at hinv
    exact congrArg (fun w ↦ ((veroneseSectionMaps A' 2).2 V.toOpens)
      ((TauCeti.GradedAlgebra.veroneseMap 2 P) w)) hinv
  have hnat := Proj.map_veroneseMap_comp_veroneseIso_hom 2 P hP
  erw [relativeProjVeroneseChartIso_hom A 2 U, relativeProjVeroneseChartIso_hom A' 2 V,
    Proj.mapIso_hom, Proj.mapIso_hom]
  refine Eq.symm ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) hnat.symm).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
  exact (Proj.map_comp _ _ _ _).symm.trans
    ((Proj.map_congr hsect.symm _ _).trans (Proj.map_comp _ _ _ _))

/-- Naturality of the chart Veronese isomorphism under pullback. -/
private theorem quadraticVeroneseBaseChangeChart_S1 {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X) (Df : QuasicoherentSheaf Y)
    (hDf : (QuasicoherentSheaf.pullback f).obj D = Df)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
    Proj.map (((veroneseSectionMaps ((gradedSymmetricAlgebra Y).obj Df) 2).2 (V : Y.Opens)).comp ((TauCeti.GradedAlgebra.veroneseMap 2 ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫ eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj D) hVU))).comp ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 (U : X.Opens))))
        (quadraticVeroneseBaseChangeChart_irr_veronese U V ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫ eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj D) hVU))
          (quadraticVeroneseBaseChangeChart_irr_pullback_comp_iso f (pullbackGradedSymmetricAlgebraIso f D ≪≫ eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf)) U V hVU)) ≫
        (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 ⟨U.1, U.2⟩).hom =
      (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra Y).obj Df) 2 ⟨V.1, V.2⟩).hom ≫
        Proj.map ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f D ≪≫ eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom (V : Y.Opens)).comp (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f ((gradedSymmetricAlgebra X).obj D) hVU))
          (quadraticVeroneseBaseChangeChart_irr_pullback_comp_iso f (pullbackGradedSymmetricAlgebraIso f D ≪≫ eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf)) U V hVU) := by
  exact quadraticVeroneseBaseChangeChart_S1_generic ⟨U.1, U.2⟩ ⟨V.1, V.2⟩
    ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso
      (pullbackGradedSymmetricAlgebraIso f D ≪≫
        eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf))).hom
        (V : Y.Opens)).comp
      (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
        ((gradedSymmetricAlgebra X).obj D) hVU))
    (quadraticVeroneseBaseChangeChart_irr_pullback_comp_iso f
      (pullbackGradedSymmetricAlgebraIso f D ≪≫
        eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf)) U V hVU)
    (quadraticVeroneseBaseChangeChart_irr_veronese U V _
      (quadraticVeroneseBaseChangeChart_irr_pullback_comp_iso f
        (pullbackGradedSymmetricAlgebraIso f D ≪≫
          eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf)) U V hVU))

/-- Applying an `eqToHom` map on sections is the corresponding cast. -/
private theorem quadraticVeroneseBaseChangeChart_eqToHom_app_cast {Y : Scheme} (V : Y.Opens)
    (F G : Y.Modules) (h : F = G) (x : Γ(F, V)) :
    (eqToHom h).app V x =
      cast (congrArg (fun H => ((Scheme.Modules.sectionsFunctor V).obj H : Type _)) h) x := by
  cases h
  rfl

/-- The chart section map of `m` is the transport of the pullback of sections
along the identification of the two pullback modules. -/
private theorem quadraticVeroneseBaseChangeChart_hm_transport {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X) (Df : QuasicoherentSheaf Y)
    (hDf : (QuasicoherentSheaf.pullback f).obj D = Df)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
    [Module Γ(X, (U : X.Opens)) Γ(D.obj, (U : X.Opens))]
    [Module Γ(Y, (V : Y.Opens)) Γ(Df.obj, (V : Y.Opens))]
    [Module Γ(Y, (V : Y.Opens)) Γ((Scheme.Modules.pullback f).obj D.obj, (V : Y.Opens))]
    (m : Γ(D.obj, (U : X.Opens)) →ₛₗ[((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)]
      Γ(Df.obj, (V : Y.Opens)))
    (hm : ∀ s, m s = Scheme.Modules.Hom.app (eqToHom (congrArg (fun F : QuasicoherentSheaf Y => F.obj) hDf)) (V : Y.Opens)
      (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm) (V : Y.Opens)
        (f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU s))) :
    ∀ s, m s =
      Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm ≫ eqToHom (congrArg (fun F : QuasicoherentSheaf Y => F.obj) hDf)) (V : Y.Opens)
        (f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU s) := by
  intro s
  rw [hm s]
  exact rfl

universe u

/-- Composition of `Proj.map` along a commuting square of graded ring
homomorphisms. -/
private theorem quadraticVeroneseBaseChangeChart_map_comp_congr
    {A B C D σ τ ψ κ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    [CommRing C] [SetLike ψ C] [AddSubgroupClass ψ C]
    [CommRing D] [SetLike κ D] [AddSubgroupClass κ D]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒞 : ℕ → ψ} {𝒟 : ℕ → κ}
    [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞] [GradedRing 𝒟]
    (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒞) (h : 𝒜 →+*ᵍ 𝒟) (k : 𝒟 →+*ᵍ 𝒞)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜))
    (hg : HomogeneousIdeal.irrelevant 𝒞 ≤ HomogeneousIdeal.map g (HomogeneousIdeal.irrelevant ℬ))
    (hh : HomogeneousIdeal.irrelevant 𝒟 ≤ HomogeneousIdeal.map h (HomogeneousIdeal.irrelevant 𝒜))
    (hk : HomogeneousIdeal.irrelevant 𝒞 ≤ HomogeneousIdeal.map k (HomogeneousIdeal.irrelevant 𝒟))
    (heq : g.comp f = k.comp h) :
    Proj.map g hg ≫ Proj.map f hf = Proj.map k hk ≫ Proj.map h hh :=
  (Proj.map_comp f g hf hg).symm.trans
    ((Proj.map_congr heq (HomogeneousIdeal.irrelevant_le_map_comp hf hg)
      (HomogeneousIdeal.irrelevant_le_map_comp hh hk)).trans (Proj.map_comp h k hh hk))

/-- First half of the purely categorical assembly: from the first chart
formula, the degree-one compatibilities, and the Veronese square. -/
private theorem quadraticVeroneseBaseChangeChart_assembleL
    {W C R VR BR CS R' VR' BR' CN PM PS : Scheme}
    {MAP : W ⟶ C} {CTD : C ⟶ R} {INVA : R ⟶ VR} {PMX : VR ⟶ BR} {CFD2 : BR ⟶ CS}
    {CTDF : W ⟶ R'} {INVAP : R' ⟶ VR'} {PMV : VR' ⟶ VR} {PMA : R' ⟶ R}
    {PMY : VR' ⟶ BR'} {PMB : BR' ⟶ BR} {CFDF2 : BR' ⟶ CN} {MAP2 : CN ⟶ CS}
    {ιD : C ⟶ PM} {VerD : PM ⟶ PS} {ιS : CS ⟶ PS}
    (hchart1 : ιD ≫ VerD = CTD ≫ INVA ≫ PMX ≫ CFD2 ≫ ιS)
    (hKA : MAP ≫ CTD = CTDF ≫ PMA)
    (hS1inv : INVAP ≫ PMV = PMA ≫ INVA)
    (hS2 : PMV ≫ PMX = PMY ≫ PMB)
    (hKB : PMB ≫ CFD2 = CFDF2 ≫ MAP2) :
    MAP ≫ ιD ≫ VerD = CTDF ≫ INVAP ≫ PMY ≫ CFDF2 ≫ MAP2 ≫ ιS := by
  rw [hchart1, ← CategoryTheory.Category.assoc MAP CTD _, hKA,
    CategoryTheory.Category.assoc CTDF PMA _, ← CategoryTheory.Category.assoc PMA INVA _,
    ← hS1inv, CategoryTheory.Category.assoc INVAP PMV _,
    ← CategoryTheory.Category.assoc PMV PMX _, hS2, CategoryTheory.Category.assoc PMY PMB _,
    ← CategoryTheory.Category.assoc PMB CFD2 ιS, hKB, CategoryTheory.Category.assoc CFDF2 MAP2 ιS]

/-- Second half of the purely categorical assembly: from the second chart
formula and the chart formula for the bundle map. -/
private theorem quadraticVeroneseBaseChangeChart_assembleR
    {W R' VR' BR' CN PN PS PBd CS : Scheme}
    {CTDF : W ⟶ R'} {INVAP : R' ⟶ VR'} {PMY : VR' ⟶ BR'} {CFDF2 : BR' ⟶ CN}
    {MAP2 : CN ⟶ CS} {ιS : CS ⟶ PS} {ιM : W ⟶ PBd} {VerDf : PBd ⟶ PN}
    {ιN : CN ⟶ PN} {BND : PN ⟶ PS}
    (hchart2 : ιM ≫ VerDf = CTDF ≫ INVAP ≫ PMY ≫ CFDF2 ≫ ιN)
    (hm2 : ιN ≫ BND = MAP2 ≫ ιS) :
    CTDF ≫ INVAP ≫ PMY ≫ CFDF2 ≫ MAP2 ≫ ιS = ιM ≫ VerDf ≫ BND := by
  rw [← CategoryTheory.Category.assoc ιM VerDf BND, hchart2,
    CategoryTheory.Category.assoc CTDF _ _, CategoryTheory.Category.assoc INVAP _ _,
    CategoryTheory.Category.assoc PMY _ _, CategoryTheory.Category.assoc CFDF2 ιN BND, hm2]

/-- Scheme-level Veronese square from a graded square, for general graded
sections maps. -/
private theorem quadraticVeroneseBaseChangeChart_schemeS2 {X Y : Scheme}
    {A : GradedQuasicoherentAlgebra X} {A' : GradedQuasicoherentAlgebra Y}
    {B : GradedQuasicoherentAlgebra X} {B' : GradedQuasicoherentAlgebra Y}
    {U : X.Opens} {V : Y.Opens}
    (P_B : B.obj.gradedSectionsGrading U →+*ᵍ B'.obj.gradedSectionsGrading V)
    (P_V : (veroneseGradedAlgebra A 2).obj.gradedSectionsGrading U →+*ᵍ
      (veroneseGradedAlgebra A' 2).obj.gradedSectionsGrading V)
    (φ : B.obj ⟶ (veroneseGradedAlgebra A 2).obj)
    (φf : B'.obj ⟶ (veroneseGradedAlgebra A' 2).obj)
    (hP_B : HomogeneousIdeal.irrelevant (B'.obj.gradedSectionsGrading V) ≤
      (HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U)).map P_B)
    (hP_V : HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra A' 2).obj.gradedSectionsGrading V) ≤
      (HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra A 2).obj.gradedSectionsGrading U)).map P_V)
    (hφ : HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra A 2).obj.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ U))
    (hφf : HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra A' 2).obj.gradedSectionsGrading V) ≤
      (HomogeneousIdeal.irrelevant (B'.obj.gradedSectionsGrading V)).map
        (CommMon.gradedSectionsGradedHom φf V))
    (heq : P_V.comp (CommMon.gradedSectionsGradedHom φ U) =
      (CommMon.gradedSectionsGradedHom φf V).comp P_B) :
    Proj.map P_V hP_V ≫ Proj.map (CommMon.gradedSectionsGradedHom φ U) hφ =
      Proj.map (CommMon.gradedSectionsGradedHom φf V) hφf ≫ Proj.map P_B hP_B :=
  quadraticVeroneseBaseChangeChart_map_comp_congr
    (CommMon.gradedSectionsGradedHom φ U) P_V P_B
    (CommMon.gradedSectionsGradedHom φf V) hφ hP_V hP_B hφf heq

/-- Scheme-level degree-one compatibility for `Sym (Sym² D)`, for general
graded sections maps. -/
private theorem quadraticVeroneseBaseChangeChart_schemeKB {X Y : Scheme}
    (E : QuasicoherentSheaf X) (Ef : QuasicoherentSheaf Y)
    (U : X.affineOpens) (V : Y.affineOpens)
    (P_B : ((gradedSymmetricAlgebra X).obj E).obj.gradedSectionsGrading (U : X.Opens) →+*ᵍ
      ((gradedSymmetricAlgebra Y).obj Ef).obj.gradedSectionsGrading (V : Y.Opens))
    (hP_B : HomogeneousIdeal.irrelevant
        (((gradedSymmetricAlgebra Y).obj Ef).obj.gradedSectionsGrading (V : Y.Opens)) ≤
      (HomogeneousIdeal.irrelevant
        (((gradedSymmetricAlgebra X).obj E).obj.gradedSectionsGrading (U : X.Opens))).map P_B)
    (ρ : Γ(X, (U : X.Opens)) →+* Γ(Y, (V : Y.Opens)))
    (m₂ : ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj E.obj) →ₛₗ[ρ]
      ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).obj Ef.obj))
    (hs₂ : Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range m₂) = ⊤)
    (hf : HomogeneousIdeal.irrelevant
        (((gradedSymmetricAlgebra X).obj E).obj.gradedSectionsGrading (U : X.Opens)) ≤
      (HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(X, (U : X.Opens))
          ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj E.obj))).map
        (Stack.symmetricAlgebraSectionsGradedHom E (U : X.Opens) U.2))
    (hh : HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(Y, (V : Y.Opens))
          ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).obj Ef.obj)) ≤
      (HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(X, (U : X.Opens))
          ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj E.obj))).map
        (SymmetricAlgebra.hironakaGradedMap ρ m₂))
    (hk : HomogeneousIdeal.irrelevant
        (((gradedSymmetricAlgebra Y).obj Ef).obj.gradedSectionsGrading (V : Y.Opens)) ≤
      (HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(Y, (V : Y.Opens))
          ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).obj Ef.obj))).map
        (Stack.symmetricAlgebraSectionsGradedHom Ef (V : Y.Opens) V.2))
    (heq : P_B.comp (Stack.symmetricAlgebraSectionsGradedHom E (U : X.Opens) U.2) =
      (Stack.symmetricAlgebraSectionsGradedHom Ef (V : Y.Opens) V.2).comp
        (SymmetricAlgebra.hironakaGradedMap ρ m₂)) :
    letI : Module Γ(X, (U : X.Opens)) Γ(E.obj, (U : X.Opens)) := ModuleCat.isModule _
    letI : Module Γ(Y, (V : Y.Opens)) Γ(Ef.obj, (V : Y.Opens)) := ModuleCat.isModule _
    Proj.map P_B hP_B ≫ Stack.projectiveBundleChartFromRelProj E ⟨U.1, U.2⟩ =
      Stack.projectiveBundleChartFromRelProj Ef ⟨V.1, V.2⟩ ≫
        affineProjectiveBundle.mapHom (CommRingCat.ofHom ρ) m₂ hs₂ := by
  show Proj.map P_B hP_B ≫
      Proj.map (Stack.symmetricAlgebraSectionsGradedHom E (U : X.Opens) U.2) hf =
    Proj.map (Stack.symmetricAlgebraSectionsGradedHom Ef (V : Y.Opens) V.2) hk ≫
      Proj.map (SymmetricAlgebra.hironakaGradedMap ρ m₂) hh
  exact quadraticVeroneseBaseChangeChart_map_comp_congr
    (Stack.symmetricAlgebraSectionsGradedHom E (U : X.Opens) U.2) P_B
    (SymmetricAlgebra.hironakaGradedMap ρ m₂)
    (Stack.symmetricAlgebraSectionsGradedHom Ef (V : Y.Opens) V.2) hf hP_B hh hk heq

/-- Scheme-level degree-one compatibility for `Sym D`, for general graded sections maps. -/
private theorem quadraticVeroneseBaseChangeChart_schemeKA {X Y : Scheme}
    (E : QuasicoherentSheaf X) (Ef : QuasicoherentSheaf Y)
    (U : X.affineOpens) (V : Y.affineOpens)
    (P_A : ((gradedSymmetricAlgebra X).obj E).obj.gradedSectionsGrading (U : X.Opens) →+*ᵍ
      ((gradedSymmetricAlgebra Y).obj Ef).obj.gradedSectionsGrading (V : Y.Opens))
    (hP_A : HomogeneousIdeal.irrelevant
        (((gradedSymmetricAlgebra Y).obj Ef).obj.gradedSectionsGrading (V : Y.Opens)) ≤
      (HomogeneousIdeal.irrelevant
        (((gradedSymmetricAlgebra X).obj E).obj.gradedSectionsGrading (U : X.Opens))).map P_A)
    (ρ : Γ(X, (U : X.Opens)) →+* Γ(Y, (V : Y.Opens)))
    (m : ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj E.obj) →ₛₗ[ρ]
      ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).obj Ef.obj))
    (hs : Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range m) = ⊤)
    (hf : HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(X, (U : X.Opens))
          ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj E.obj)) ≤
      (HomogeneousIdeal.irrelevant
        (((gradedSymmetricAlgebra X).obj E).obj.gradedSectionsGrading (U : X.Opens))).map
        (Stack.symmetricAlgebraSectionsGradedHomInv E (U : X.Opens) U.2))
    (hh : HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(Y, (V : Y.Opens))
          ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).obj Ef.obj)) ≤
      (HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(X, (U : X.Opens))
          ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj E.obj))).map
        (SymmetricAlgebra.hironakaGradedMap ρ m))
    (hk : HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(Y, (V : Y.Opens))
          ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).obj Ef.obj)) ≤
      (HomogeneousIdeal.irrelevant
        (((gradedSymmetricAlgebra Y).obj Ef).obj.gradedSectionsGrading (V : Y.Opens))).map
        (Stack.symmetricAlgebraSectionsGradedHomInv Ef (V : Y.Opens) V.2))
    (heq : (SymmetricAlgebra.hironakaGradedMap ρ m).comp
        (Stack.symmetricAlgebraSectionsGradedHomInv E (U : X.Opens) U.2) =
      (Stack.symmetricAlgebraSectionsGradedHomInv Ef (V : Y.Opens) V.2).comp P_A) :
    letI : Module Γ(X, (U : X.Opens)) Γ(E.obj, (U : X.Opens)) := ModuleCat.isModule _
    letI : Module Γ(Y, (V : Y.Opens)) Γ(Ef.obj, (V : Y.Opens)) := ModuleCat.isModule _
    affineProjectiveBundle.mapHom (CommRingCat.ofHom ρ) m hs ≫
        Stack.projectiveBundleChartToRelProj E U =
      Stack.projectiveBundleChartToRelProj Ef V ≫ Proj.map P_A hP_A := by
  show Proj.map (SymmetricAlgebra.hironakaGradedMap ρ m) hh ≫
      Proj.map (Stack.symmetricAlgebraSectionsGradedHomInv E (U : X.Opens) U.2) hf =
    Proj.map (Stack.symmetricAlgebraSectionsGradedHomInv Ef (V : Y.Opens) V.2) hk ≫
      Proj.map P_A hP_A
  exact quadraticVeroneseBaseChangeChart_map_comp_congr
    (Stack.symmetricAlgebraSectionsGradedHomInv E (U : X.Opens) U.2)
    (SymmetricAlgebra.hironakaGradedMap ρ m) P_A
    (Stack.symmetricAlgebraSectionsGradedHomInv Ef (V : Y.Opens) V.2) hf hh hP_A hk heq

/-- Main proof of the chart formula. -/
private theorem quadraticVeroneseBaseChangeChart_main {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X)
    (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
    let M : Y.Modules := (Scheme.Modules.pullback f).obj D.obj
    letI : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback f D.obj
    let Df : QuasicoherentSheaf Y := ⟨M, inferInstance⟩
    let S : X.Modules := (SheafOfModules.symmetricPower X.sheaf 2).obj D.obj
    let N : Y.Modules := (SheafOfModules.symmetricPower Y.sheaf 2).obj M
    let c : (Scheme.Modules.pullback f).obj S ≅ N :=
      asIso ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj)
    letI : Module Γ(X, (U : X.Opens)) Γ(D.obj, (U : X.Opens)) := ModuleCat.isModule _
    ∀ (m : Γ(D.obj, (U : X.Opens)) →ₛₗ[
        (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
        Γ(M, (V : Y.Opens))),
      (∀ s, m s = f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU s) →
      ∀ hs : Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range m) = ⊤,
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)) m hs ≫
            colimit.ι (projectiveBundleGluingData D.obj).functor U ≫ quadraticVeroneseMap D =
          colimit.ι (projectiveBundleGluingData M).functor V ≫
            quadraticVeroneseMap Df ≫ Scheme.Modules.projectiveBundleMap f S N c.hom := by
  intro M Df S N c m hm hs
  letI : Module Γ(Y, (V : Y.Opens)) Γ(M, (V : Y.Opens)) := ModuleCat.isModule _
  haveI : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback f D.obj
  haveI : N.IsQuasicoherent := inferInstance
  have hM : ((QuasicoherentSheaf.pullback f).obj D).obj = M :=
    QuasicoherentSheaf.pullback_obj_obj f D
  have hDf : (QuasicoherentSheaf.pullback f).obj D = Df :=
    ObjectProperty.FullSubcategory.ext hM
  letI : Module Γ(X, (U : X.Opens)) Γ(D.obj, (U : X.Opens)) := ModuleCat.isModule _
  letI : Module Γ(Y, (V : Y.Opens)) Γ(Df.obj, (V : Y.Opens)) := ModuleCat.isModule _
  have hm' : ∀ s : Γ(D.obj, (U : X.Opens)), m s =
      Scheme.Modules.Hom.app (eqToHom (congrArg (fun F : QuasicoherentSheaf Y => F.obj) hDf)) (V : Y.Opens)
        (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm) (V : Y.Opens)
          (f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU s)) := by
    intro s
    rw [hm s]
    calc (f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU s) =
          Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D)) (V : Y.Opens)
            (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm) (V : Y.Opens)
              (f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU s)) :=
        (Scheme.Modules.eqToHom_app_eqToHom_symm_app _ _ _).symm
      _ = Scheme.Modules.Hom.app (eqToHom (congrArg (fun F : QuasicoherentSheaf Y => F.obj) hDf)) (V : Y.Opens)
            (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm) (V : Y.Opens)
              (f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU s)) :=
        rfl
  let Df₂ : QuasicoherentSheaf Y :=
    ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj M, inferInstance⟩
  let D₂ : QuasicoherentSheaf X :=
    ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D.obj, inferInstance⟩
  letI : Module Γ(X, (U : X.Opens)) Γ(D.obj, (U : X.Opens)) := ModuleCat.isModule _
  letI : Module Γ(Y, (V : Y.Opens)) Γ(Df.obj, (V : Y.Opens)) := ModuleCat.isModule _
  letI : Module Γ(X, (U : X.Opens)) Γ(D₂.obj, (U : X.Opens)) := ModuleCat.isModule _
  letI : Module Γ(Y, (V : Y.Opens)) Γ(Df₂.obj, (V : Y.Opens)) := ModuleCat.isModule _
  let A := (gradedSymmetricAlgebra X).obj D
  let A' := (gradedSymmetricAlgebra Y).obj Df
  let B := (gradedSymmetricAlgebra X).obj D₂
  let B' := (gradedSymmetricAlgebra Y).obj Df₂
  have hirrφ : ∀ {T : Scheme} (E : QuasicoherentSheaf T) (W : T.Opens) (hW : IsAffineOpen W),
      HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra ((gradedSymmetricAlgebra T).obj E) 2).obj.gradedSectionsGrading W) ≤
      (HomogeneousIdeal.irrelevant
        (((gradedSymmetricAlgebra T).obj
          ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj E.obj, inferInstance⟩).obj.gradedSectionsGrading W)).map
        (CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom E).hom W) :=
    fun E W hW ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
      have := quadraticVeroneseAlgebraHom_epi E i hi
      CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi
        (quadraticVeroneseAlgebraHom E).hom W hW i
  let ρ : Γ(X, (U : X.Opens)) →+* Γ(Y, (V : Y.Opens)) :=
    (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom
  have hρ : ∀ r : Γ(X, (U : X.Opens)), ρ r = f.appLE (U : X.Opens) (V : Y.Opens) hVU r :=
    fun r => rfl
  let t : (GradedQuasicoherentAlgebra.pullback f).obj A ≅ A' :=
    pullbackGradedSymmetricAlgebraIso f D ≪≫
      eqToIso (congrArg (gradedSymmetricAlgebra Y).obj hDf)
  let αiso : (GradedQuasicoherentAlgebra.pullback f).obj B ≅ B' :=
    pullbackGradedSymmetricAlgebraIso f D₂ ≪≫
      (gradedSymmetricAlgebra Y).mapIso (ObjectProperty.isoMk _
        (eqToIso (QuasicoherentSheaf.pullback_obj_obj f D₂) ≪≫ c))
  let α : (GradedQuasicoherentAlgebra.pullback f).obj B ⟶ B' := αiso.hom
  let P_A : A.obj.gradedSectionsGrading (U : X.Opens) →+*ᵍ
      A'.obj.gradedSectionsGrading (V : Y.Opens) :=
    (CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso t).hom (V : Y.Opens)).comp
      (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f A hVU)
  let P_B : B.obj.gradedSectionsGrading (U : X.Opens) →+*ᵍ
      B'.obj.gradedSectionsGrading (V : Y.Opens) :=
    (CommMon.gradedSectionsGradedHom α.hom (V : Y.Opens)).comp
      (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f B hVU)
  let P_V : (veroneseGradedAlgebra A 2).obj.gradedSectionsGrading (U : X.Opens) →+*ᵍ
      (veroneseGradedAlgebra A' 2).obj.gradedSectionsGrading (V : Y.Opens) :=
    ((veroneseSectionMaps A' 2).2 (V : Y.Opens)).comp
      ((TauCeti.GradedAlgebra.veroneseMap 2 P_A).comp ((veroneseSectionMaps A 2).1 (U : X.Opens)))
  have hPAirr : HomogeneousIdeal.irrelevant (A'.obj.gradedSectionsGrading (V : Y.Opens)) ≤
      (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading (U : X.Opens))).map P_A :=
    quadraticVeroneseBaseChangeChart_irr_pullback_comp_iso f t U V hVU
  haveI : IsIso α.hom := (ObjectProperty.ι _).map_isIso αiso.hom

  have hPBirr : HomogeneousIdeal.irrelevant (B'.obj.gradedSectionsGrading (V : Y.Opens)) ≤
      (HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading (U : X.Opens))).map P_B := quadraticVeroneseBaseChangeChart_irr_pullback_comp_iso f αiso U V hVU

  have hPVirr : HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra A' 2).obj.gradedSectionsGrading (V : Y.Opens)) ≤
      (HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra A 2).obj.gradedSectionsGrading (U : X.Opens))).map P_V := quadraticVeroneseBaseChangeChart_irr_veronese U V P_A hPAirr

  -- Chart formula for the quadratic Veronese map.
  -- The chart map of the bundle map for the comparison `c`.
  obtain ⟨m₂, hm₂, hs₂, hm₂chart⟩ :=
    Scheme.Modules.projectiveBundleMap_chart f S N c.hom U V hVU
  -- Degree-two formula on sections.
  -- The degree-one compatibility for `A`.
  have hKA := quadraticVeroneseBaseChangeChart_KA f D Df hDf U V hVU m hm'

  -- The degree-one compatibility for `B`.
  have hKB := quadraticVeroneseBaseChangeChart_KB f D Df hDf U V hVU c m₂ hm₂

  -- The graded square intertwining the Veronese algebra maps.
  have hc : c.hom = ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj) ≫
      eqToHom (congrArg (fun M : Y.Modules => (SheafOfModules.symmetricPower Y.sheaf 2).obj M)
        ((QuasicoherentSheaf.pullback_obj_obj f D).symm.trans
          (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf))) := by
    have heq : (QuasicoherentSheaf.pullback_obj_obj f D).symm.trans
          (congrArg (fun G : QuasicoherentSheaf Y => G.obj) hDf) =
        Eq.refl ((Scheme.Modules.pullback f).obj D.obj) := rfl
    show (asIso ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj)).hom = _
    rw [heq]
    simp
  have hS2 := quadraticVeroneseBaseChangeChart_S2 f D Df hDf U V hVU c hc

  -- Naturality of the chart Veronese isomorphism for `P_A` and `P_V`.
  have hS1 := quadraticVeroneseBaseChangeChart_S1 f D Df hDf U V hVU

  -- Scheme-level consequences.
  have hKAscheme : affineProjectiveBundle.mapHom (CommRingCat.ofHom ρ) m hs ≫
        Stack.projectiveBundleChartToRelProj D U =
      Stack.projectiveBundleChartToRelProj Df V ≫
        Proj.map P_A hPAirr := by
    exact quadraticVeroneseBaseChangeChart_schemeKA D Df U V P_A hPAirr ρ m hs
      (Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant D (U : X.Opens) U.2)
      (SymmetricAlgebra.irrelevant_le_map_gradedMap ρ m hs)
      (Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant Df (V : Y.Opens) V.2) hKA.symm
  have hS1inv := quadraticVeroneseBaseChangeChart_iso_inv_congr
      (relativeProjVeroneseChartIso A 2 ⟨U.1, U.2⟩)
      (relativeProjVeroneseChartIso A' 2 ⟨V.1, V.2⟩) (Proj.map P_V hPVirr)
      (Proj.map P_A hPAirr) hS1
  have hS2scheme := quadraticVeroneseBaseChangeChart_schemeS2 P_B P_V
      (quadraticVeroneseAlgebraHom D).hom (quadraticVeroneseAlgebraHom Df).hom
      hPBirr hPVirr (hirrφ D (U : X.Opens) U.2) (hirrφ Df (V : Y.Opens) V.2) hS2.symm
  have hKBscheme := quadraticVeroneseBaseChangeChart_schemeKB D₂ Df₂ U V P_B hPBirr ρ m₂ hs₂
      (Stack.symmetricAlgebraSectionsGradedHom_irrelevant D₂ (U : X.Opens) U.2)
      (SymmetricAlgebra.irrelevant_le_map_gradedMap ρ m₂ hs₂)
      (Stack.symmetricAlgebraSectionsGradedHom_irrelevant Df₂ (V : Y.Opens) V.2) hKB
  have hchart1 := quadraticVeroneseBaseChangeChart_chart D U
  have hchart2 := quadraticVeroneseBaseChangeChart_chart Df V
  exact (@quadraticVeroneseBaseChangeChart_assembleL ((projectiveBundleGluingData M).functor.obj V) ((projectiveBundleGluingData D.obj).functor.obj U) (((gradedSymmetricAlgebra X).obj D).obj.relativeProjGluingData.functor.obj ⟨U.1, U.2⟩) ((veroneseGradedAlgebra A 2).obj.relativeProjGluingData.functor.obj ⟨U.1, U.2⟩) (((gradedSymmetricAlgebra X).obj D₂).obj.relativeProjGluingData.functor.obj ⟨U.1, U.2⟩) ((projectiveBundleGluingData S).functor.obj U) (((gradedSymmetricAlgebra Y).obj Df).obj.relativeProjGluingData.functor.obj ⟨V.1, V.2⟩) ((veroneseGradedAlgebra A' 2).obj.relativeProjGluingData.functor.obj ⟨V.1, V.2⟩) (((gradedSymmetricAlgebra Y).obj Df₂).obj.relativeProjGluingData.functor.obj ⟨V.1, V.2⟩) ((projectiveBundleGluingData N).functor.obj V) (colimit (projectiveBundleGluingData D.obj).functor) (colimit (projectiveBundleGluingData S).functor) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hchart1 hKAscheme hS1inv hS2scheme hKBscheme).trans
    (@quadraticVeroneseBaseChangeChart_assembleR ((projectiveBundleGluingData M).functor.obj V) (((gradedSymmetricAlgebra Y).obj Df).obj.relativeProjGluingData.functor.obj ⟨V.1, V.2⟩) ((veroneseGradedAlgebra A' 2).obj.relativeProjGluingData.functor.obj ⟨V.1, V.2⟩) (((gradedSymmetricAlgebra Y).obj Df₂).obj.relativeProjGluingData.functor.obj ⟨V.1, V.2⟩) ((projectiveBundleGluingData N).functor.obj V) (colimit (projectiveBundleGluingData N).functor) (colimit (projectiveBundleGluingData S).functor) (colimit (projectiveBundleGluingData M).functor) ((projectiveBundleGluingData S).functor.obj U) _ _ _ _ _ _ _ _ _ _ hchart2 hm₂chart)

/-- The pullback formula for the quadratic Veronese map on a pair of affine
opens, with the map on the source chart given by pullback of sections. -/
@[blueprint "quadratic_veronese_base_change_chart"]
theorem quadraticVeroneseMap_baseChange_chart {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X)
    (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
    let M : Y.Modules := (Scheme.Modules.pullback f).obj D.obj
    letI : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback f D.obj
    let Df : QuasicoherentSheaf Y := ⟨M, inferInstance⟩
    let S : X.Modules := (SheafOfModules.symmetricPower X.sheaf 2).obj D.obj
    let N : Y.Modules := (SheafOfModules.symmetricPower Y.sheaf 2).obj M
    let c : (Scheme.Modules.pullback f).obj S ≅ N :=
      asIso ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj)
    letI : Module Γ(X, (U : X.Opens)) Γ(D.obj, (U : X.Opens)) := ModuleCat.isModule _
    ∀ (m : Γ(D.obj, (U : X.Opens)) →ₛₗ[
        (Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom]
        Γ(M, (V : Y.Opens))),
      (∀ s, m s = f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU s) →
      ∀ hs : Submodule.span (Γ(Y, (V : Y.Opens))) (Set.range m) = ⊤,
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)) m hs ≫
            colimit.ι (projectiveBundleGluingData D.obj).functor U ≫ quadraticVeroneseMap D =
          colimit.ι (projectiveBundleGluingData M).functor V ≫
            quadraticVeroneseMap Df ≫ Scheme.Modules.projectiveBundleMap f S N c.hom := by
  intro M Df S N c m hm hs
  exact quadraticVeroneseBaseChangeChart_main f D U V hVU m hm hs

end HodgeAtoms
