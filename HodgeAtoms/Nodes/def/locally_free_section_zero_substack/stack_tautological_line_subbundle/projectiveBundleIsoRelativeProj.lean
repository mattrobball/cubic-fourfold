module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleChartToRelProj
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import TauCeti.CategoryTheory.EquivalenceRelation

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
section SchemeTautological

variable {T : Scheme.{u}}

/-- The graded ring isomorphism `Sym_{Γ(T, U)} Γ(D, U) ≃+*ᵍ ⨁ n, Γ(Symⁿ D, U)` over an affine
open `U` of `T`. -/
def symmetricAlgebraSectionsGradedHom (D : QuasicoherentSheaf T) (U : T.Opens)
    (hU : IsAffineOpen U) :
    SymmetricAlgebra.grading Γ(T, U) ((Scheme.Modules.sectionsFunctor U).obj D.obj) →+*ᵍ
      ((gradedSymmetricAlgebra T).obj D).obj.gradedSectionsGrading U where
  toRingHom := (gradedSymmetricAlgebraSectionsEquiv D hU).toRingHom
  map_mem {n x} hx := (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff D hU n x).mpr hx

end SchemeTautological

section SchemeTautological

variable {T : Scheme.{u}}

lemma symmetricAlgebraSectionsGradedHom_irrelevant (D : QuasicoherentSheaf T) (U : T.Opens)
    (hU : IsAffineOpen U) :
    HomogeneousIdeal.irrelevant (((gradedSymmetricAlgebra T).obj D).obj.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(T, U) ((Scheme.Modules.sectionsFunctor U).obj D.obj))).map
        (symmetricAlgebraSectionsGradedHom D U hU) := by
  exact HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (gradedSymmetricAlgebraSectionsEquiv D hU).surjective

end SchemeTautological

section SchemeTautological

variable {T : Scheme.{u}}

/-- On an affine open `U` of `T`, the inverse chart morphism from TauCeti's relative `Proj`
chart to Hironaka's projective bundle chart. -/
def projectiveBundleChartFromRelProj (D : QuasicoherentSheaf T) (U : T.AffineZariskiSite) :
    ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor.obj U ⟶
      (projectiveBundleGluingData (D.obj : T.Modules)).functor.obj ⟨U.1, U.2⟩ :=
  Proj.map (symmetricAlgebraSectionsGradedHom D U.1 U.2)
    (symmetricAlgebraSectionsGradedHom_irrelevant D U.1 U.2)

end SchemeTautological

section SchemeTautological

variable {T : Scheme.{u}}

/-- For the projective-bundle gluing datum `projectiveBundleGluingData` and the relative Proj
gluing datum `relativeProjGluingData` of the graded symmetric algebra, the transition map of the
former followed by the chart comparison over the target and the target relative Proj chart
inclusion equals the chart comparison over the source followed by the source chart inclusion. -/
lemma projectiveBundleChartToRelProj_naturality (D : QuasicoherentSheaf T)
    {U V : T.affineOpens} (i : U ⟶ V) :
    (projectiveBundleGluingData (D.obj : T.Modules)).functor.map i ≫
        projectiveBundleChartToRelProj D V ≫
        colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor ⟨V.1, V.2⟩ =
      projectiveBundleChartToRelProj D U ≫
        colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor ⟨U.1, U.2⟩ := by
  let F : T.Modules := D.obj
  have hsite :
      ∀ {W Z : T.AffineZariskiSite} (j : W ⟶ Z),
        (projectiveBundleGluingData F).functor.map
            (homOfLE ((Scheme.AffineZariskiSite.toOpensFunctor T).map j).le :
              (⟨W.1, W.2⟩ : T.affineOpens) ⟶ ⟨Z.1, Z.2⟩) ≫
            projectiveBundleChartToRelProj D ⟨Z.1, Z.2⟩ =
          projectiveBundleChartToRelProj D ⟨W.1, W.2⟩ ≫
            ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor.map j := by
    intro W Z j
    let jO : W.1 ⟶ Z.1 := (Scheme.AffineZariskiSite.toOpensFunctor T).map j
    have hjle : W.1 ≤ Z.1 := jO.le
    have hgrad :
        (SymmetricAlgebra.hironakaGradedMap (T.presheaf.map jO.op).hom
            (Scheme.Modules.restrictionMap F hjle)).comp
            (symmetricAlgebraSectionsGradedHomInv D Z.1 Z.2) =
          (symmetricAlgebraSectionsGradedHomInv D W.1 W.2).comp
            (((gradedSymmetricAlgebra T).obj D).obj.restrictGradedSectionsGradedHom jO) := by
      apply GradedRingHom.ext
      intro b
      let a := (gradedSymmetricAlgebraSectionsEquiv D Z.2).symm b
      have hb : gradedSymmetricAlgebraSectionsEquiv D Z.2 a = b :=
        (gradedSymmetricAlgebraSectionsEquiv D Z.2).apply_symm_apply b
      have hr : ((gradedSymmetricAlgebra T).obj D).obj.restrictGradedSectionsGradedHom jO b =
          ((gradedSymmetricAlgebra T).obj D).obj.restrictGradedSections jO b :=
        RingHom.congr_fun
          (((gradedSymmetricAlgebra T).obj D).obj.restrictGradedSectionsGradedHom_toRingHom jO) b
      refine (GradedRingHom.comp_apply _ _ b).trans
        (Eq.trans ?_ (GradedRingHom.comp_apply _ _ b).symm)
      refine Eq.trans ?_ (congrArg (symmetricAlgebraSectionsGradedHomInv D W.1 W.2) hr.symm)
      change SymmetricAlgebra.hironakaGradedMap (T.presheaf.map jO.op).hom
          (Scheme.Modules.restrictionMap F hjle) a =
        (gradedSymmetricAlgebraSectionsEquiv D W.2).symm
          (((gradedSymmetricAlgebra T).obj D).obj.restrictGradedSections jO b)
      have hmap : (SymmetricAlgebra.hironakaGradedMap (T.presheaf.map jO.op).hom
          (Scheme.Modules.restrictionMap F hjle)).toRingHom =
        SymmetricAlgebra.mapₛₗ
          ((ModuleCat.semilinearMapAddEquiv (T.presheaf.map jO.op).hom _ _).symm
            (PresheafOfModulesOfCommRing.map (R := T.presheaf) F.val jO.op)) := by
        let _ := SymmetricAlgebra.algebraOfRingHom (N := Γ(F, W.1)) (T.presheaf.map jO.op).hom
        refine SymmetricAlgebra.ringHom_ext (RingHom.ext fun r => ?_) fun m => ?_
        · exact ((SymmetricAlgebra.lift (SymmetricAlgebra.ιₛₗ (T.presheaf.map jO.op).hom
            (Scheme.Modules.restrictionMap F hjle))).commutes r).trans
              (SymmetricAlgebra.mapₛₗ_algebraMap _ r).symm
        · exact (SymmetricAlgebra.lift_ι_apply _ m).trans (SymmetricAlgebra.mapₛₗ_ι _ m).symm
      have hres := gradedSymmetricAlgebraSectionsEquiv_restrict D Z.2 W.2 jO a
      rw [hb] at hres
      refine Eq.trans ?_ (congrArg (gradedSymmetricAlgebraSectionsEquiv D W.2).symm hres).symm
      refine Eq.trans ?_ ((gradedSymmetricAlgebraSectionsEquiv D W.2).symm_apply_apply _).symm
      exact RingHom.congr_fun hmap a
    exact (Proj.map_comp (symmetricAlgebraSectionsGradedHomInv D Z.1 Z.2)
      (SymmetricAlgebra.hironakaGradedMap (T.presheaf.map jO.op).hom
        (Scheme.Modules.restrictionMap F hjle)) _ _).symm.trans
      ((Proj.map_congr hgrad _ _).trans (Proj.map_comp
      (((gradedSymmetricAlgebra T).obj D).obj.restrictGradedSectionsGradedHom jO)
      (symmetricAlgebraSectionsGradedHomInv D W.1 W.2) _ _))
  let 𝒱 : U.1.toScheme.OpenCover :=
    Scheme.Cover.mkOfCovers
      (J := { f : Γ(T, V.1) // T.basicOpen f ≤ U.1 })
      (fun f => (T.basicOpen f.1).toScheme)
      (fun f => T.homOfLE f.2)
      (fun x => by
        have hxU : U.1.ι.base x ∈ U.1 := x.2
        obtain ⟨f, hfU, hxf⟩ := V.2.exists_basicOpen_le ⟨U.1.ι.base x, hxU⟩ (i.le hxU)
        refine ⟨⟨f, hfU⟩, ⟨U.1.ι.base x, hxf⟩, ?_⟩
        apply U.1.ι.isOpenEmbedding.injective
        change (T.homOfLE hfU ≫ U.1.ι).base ⟨U.1.ι.base x, hxf⟩ = U.1.ι.base x
        rw [Scheme.homOfLE_ι]
        rfl)
      (fun _ => inferInstance)
  let πU : (projectiveBundleGluingData F).functor.obj U ⟶ U.1.toScheme :=
    (projectiveBundleGluingData F).natTrans.app U
  apply Scheme.Cover.hom_ext (𝒱.pullback₁ πU)
  intro f
  let W : T.affineOpens := ⟨T.basicOpen f.1, V.2.basicOpen f.1⟩
  let jU : W ⟶ U := homOfLE f.2
  let jV : W ⟶ V := homOfLE (T.basicOpen_le f.1)
  have hpb : IsPullback
      ((projectiveBundleGluingData F).functor.map jU)
      ((projectiveBundleGluingData F).natTrans.app W)
      πU
      (𝒱.f f) :=
    (projectiveBundleGluingData F).equifibered jU
  have heq_f :
      (projectiveBundleGluingData F).functor.map jU ≫
        (projectiveBundleGluingData F).functor.map i ≫
        projectiveBundleChartToRelProj D V ≫
        colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor ⟨V.1, V.2⟩ =
      (projectiveBundleGluingData F).functor.map jU ≫
        projectiveBundleChartToRelProj D U ≫
        colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor ⟨U.1, U.2⟩ := by
    let Ws : T.AffineZariskiSite := ⟨W.1, W.2⟩
    let Vs : T.AffineZariskiSite := ⟨V.1, V.2⟩
    let Us : T.AffineZariskiSite := ⟨U.1, U.2⟩
    let jVs : Ws ⟶ Vs := homOfLE ⟨f.1, rfl⟩
    let jUs : Ws ⟶ Us :=
      homOfLE ⟨T.presheaf.map (homOfLE i.le).op f.1,
        (T.basicOpen_res f.1 (homOfLE i.le).op).trans (inf_eq_right.mpr f.2)⟩
    have hcomp : jU ≫ i = jV := Subsingleton.elim _ _
    have h1 := hsite jVs
    have h2 := hsite jUs
    calc
      (projectiveBundleGluingData F).functor.map jU ≫
          (projectiveBundleGluingData F).functor.map i ≫
          projectiveBundleChartToRelProj D V ≫
          colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor Vs
        = ((projectiveBundleGluingData F).functor.map jU ≫
            (projectiveBundleGluingData F).functor.map i) ≫
            projectiveBundleChartToRelProj D V ≫
            colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor Vs :=
              (Category.assoc _ _ _).symm
      _ = (projectiveBundleGluingData F).functor.map jV ≫
            projectiveBundleChartToRelProj D V ≫
            colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor Vs :=
              congrArg (· ≫ _)
                (((projectiveBundleGluingData F).functor.map_comp jU i).symm.trans
                  (congrArg (projectiveBundleGluingData F).functor.map hcomp))
      _ = ((projectiveBundleGluingData F).functor.map jV ≫ projectiveBundleChartToRelProj D V) ≫
            colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor Vs :=
              (Category.assoc _ _ _).symm
      _ = (projectiveBundleChartToRelProj D W ≫
            ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor.map jVs) ≫
            colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor Vs :=
              congrArg (· ≫ _) h1
      _ = projectiveBundleChartToRelProj D W ≫
            colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor Ws :=
              (Category.assoc _ _ _).trans
                (congrArg (projectiveBundleChartToRelProj D W ≫ ·)
                  (colimit.w ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor jVs))
      _ = (projectiveBundleChartToRelProj D W ≫
            ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor.map jUs) ≫
            colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor Us :=
              ((Category.assoc _ _ _).trans
                (congrArg (projectiveBundleChartToRelProj D W ≫ ·)
                  (colimit.w ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor jUs))).symm
      _ = ((projectiveBundleGluingData F).functor.map jU ≫ projectiveBundleChartToRelProj D U) ≫
            colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor Us :=
              congrArg (· ≫ _) h2.symm
      _ = (projectiveBundleGluingData F).functor.map jU ≫
            projectiveBundleChartToRelProj D U ≫
            colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor Us :=
              Category.assoc _ _ _
  let hiso := hpb.isoPullback
  apply (cancel_epi hiso.hom).mp
  have hfst : hiso.hom ≫ (𝒱.pullback₁ πU).f f =
      (projectiveBundleGluingData F).functor.map jU :=
    hpb.isoPullback_hom_fst
  calc
    hiso.hom ≫ (𝒱.pullback₁ πU).f f ≫
        (projectiveBundleGluingData F).functor.map i ≫
        projectiveBundleChartToRelProj D V ≫
        colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor ⟨V.1, V.2⟩
      = (hiso.hom ≫ (𝒱.pullback₁ πU).f f) ≫
          (projectiveBundleGluingData F).functor.map i ≫
          projectiveBundleChartToRelProj D V ≫
          colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor ⟨V.1, V.2⟩ :=
            (Category.assoc _ _ _).symm
    _ = (projectiveBundleGluingData F).functor.map jU ≫
          (projectiveBundleGluingData F).functor.map i ≫
          projectiveBundleChartToRelProj D V ≫
          colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor ⟨V.1, V.2⟩ :=
            congrArg (· ≫ _) hfst
    _ = (projectiveBundleGluingData F).functor.map jU ≫
          projectiveBundleChartToRelProj D U ≫
          colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor ⟨U.1, U.2⟩ :=
            heq_f
    _ = (hiso.hom ≫ (𝒱.pullback₁ πU).f f) ≫
          projectiveBundleChartToRelProj D U ≫
          colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor ⟨U.1, U.2⟩ :=
            congrArg (· ≫ _) hfst.symm
    _ = hiso.hom ≫ (𝒱.pullback₁ πU).f f ≫
          projectiveBundleChartToRelProj D U ≫
          colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor ⟨U.1, U.2⟩ :=
            Category.assoc _ _ _

end SchemeTautological

section SchemeTautological

variable {T : Scheme.{u}}

/-- For the relative Proj of the graded symmetric algebra, the chart comparison morphisms
`projectiveBundleChartFromRelProj` commute with restriction along morphisms in the affine Zariski
site after mapping to the projective-bundle gluing colimit. -/
lemma projectiveBundleChartFromRelProj_naturality (D : QuasicoherentSheaf T)
    {U V : T.AffineZariskiSite} (i : U ⟶ V) :
    ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor.map i ≫
        projectiveBundleChartFromRelProj D V ≫
        colimit.ι (projectiveBundleGluingData (D.obj : T.Modules)).functor ⟨V.1, V.2⟩ =
      projectiveBundleChartFromRelProj D U ≫
        colimit.ι (projectiveBundleGluingData (D.obj : T.Modules)).functor ⟨U.1, U.2⟩ := by
  let F : T.Modules := D.obj
  let iO : U.1 ⟶ V.1 := (Scheme.AffineZariskiSite.toOpensFunctor T).map i
  have hile : U.1 ≤ V.1 := iO.le
  let iA : (⟨U.1, U.2⟩ : T.affineOpens) ⟶ ⟨V.1, V.2⟩ := homOfLE hile
  have hsq :
      ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor.map i ≫
          projectiveBundleChartFromRelProj D V =
        projectiveBundleChartFromRelProj D U ≫
          (projectiveBundleGluingData F).functor.map iA := by
    have hgrad :
        (((gradedSymmetricAlgebra T).obj D).obj.restrictGradedSectionsGradedHom iO).comp
            (symmetricAlgebraSectionsGradedHom D V.1 V.2) =
          (symmetricAlgebraSectionsGradedHom D U.1 U.2).comp
            (SymmetricAlgebra.hironakaGradedMap (T.presheaf.map iO.op).hom
              (Scheme.Modules.restrictionMap F hile)) := by
      apply GradedRingHom.ext
      intro a
      have hr : ((gradedSymmetricAlgebra T).obj D).obj.restrictGradedSectionsGradedHom iO
            (symmetricAlgebraSectionsGradedHom D V.1 V.2 a) =
          ((gradedSymmetricAlgebra T).obj D).obj.restrictGradedSections iO
            (symmetricAlgebraSectionsGradedHom D V.1 V.2 a) :=
        RingHom.congr_fun
          (((gradedSymmetricAlgebra T).obj D).obj.restrictGradedSectionsGradedHom_toRingHom iO) _
      refine (GradedRingHom.comp_apply _ _ a).trans
        (Eq.trans ?_ (GradedRingHom.comp_apply _ _ a).symm)
      refine hr.trans ?_
      change ((gradedSymmetricAlgebra T).obj D).obj.restrictGradedSections iO
          (gradedSymmetricAlgebraSectionsEquiv D V.2 a) =
        gradedSymmetricAlgebraSectionsEquiv D U.2
          (SymmetricAlgebra.hironakaGradedMap (T.presheaf.map iO.op).hom
            (Scheme.Modules.restrictionMap F hile) a)
      have hmap : (SymmetricAlgebra.hironakaGradedMap (T.presheaf.map iO.op).hom
          (Scheme.Modules.restrictionMap F hile)).toRingHom =
        SymmetricAlgebra.mapₛₗ
          ((ModuleCat.semilinearMapAddEquiv (T.presheaf.map iO.op).hom _ _).symm
            (PresheafOfModulesOfCommRing.map (R := T.presheaf) F.val iO.op)) := by
        let _ := SymmetricAlgebra.algebraOfRingHom (N := Γ(F, U.1)) (T.presheaf.map iO.op).hom
        refine SymmetricAlgebra.ringHom_ext (RingHom.ext fun r => ?_) fun m => ?_
        · exact ((SymmetricAlgebra.lift (SymmetricAlgebra.ιₛₗ (T.presheaf.map iO.op).hom
            (Scheme.Modules.restrictionMap F hile))).commutes r).trans
              (SymmetricAlgebra.mapₛₗ_algebraMap _ r).symm
        · exact (SymmetricAlgebra.lift_ι_apply _ m).trans (SymmetricAlgebra.mapₛₗ_ι _ m).symm
      refine (gradedSymmetricAlgebraSectionsEquiv_restrict D V.2 U.2 iO a).trans ?_
      exact congrArg (gradedSymmetricAlgebraSectionsEquiv D U.2) (RingHom.congr_fun hmap a).symm
    exact (Proj.map_comp (symmetricAlgebraSectionsGradedHom D V.1 V.2)
      (((gradedSymmetricAlgebra T).obj D).obj.restrictGradedSectionsGradedHom iO) _ _).symm.trans
      ((Proj.map_congr hgrad _ _).trans (Proj.map_comp
      (SymmetricAlgebra.hironakaGradedMap (T.presheaf.map iO.op).hom
        (Scheme.Modules.restrictionMap F hile))
      (symmetricAlgebraSectionsGradedHom D U.1 U.2) _ _))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ colimit.ι (projectiveBundleGluingData F).functor ⟨V.1, V.2⟩) hsq).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (projectiveBundleChartFromRelProj D U ≫ ·)
    (colimit.w (projectiveBundleGluingData F).functor iA)

end SchemeTautological

section SchemeTautological

variable {T : Scheme.{u}}

theorem projectiveBundleIsoRelativeProj_hom_inv_id (D : QuasicoherentSheaf T) :
    colimit.desc (AlgebraicGeometry.projectiveBundleGluingData (D.obj : T.Modules)).functor
        { pt := colimit (CategoryTheory.CommMon.relativeProjGluingData ((gradedSymmetricAlgebra T).obj D).obj).functor
          ι :=
            { app := fun U =>
                projectiveBundleChartToRelProj D U ≫
                  colimit.ι (CategoryTheory.CommMon.relativeProjGluingData ((gradedSymmetricAlgebra T).obj D).obj).functor
                    ⟨U.1, U.2⟩
              naturality := fun U V i => by
                simpa using projectiveBundleChartToRelProj_naturality D i } } ≫
      colimit.desc (CategoryTheory.CommMon.relativeProjGluingData ((gradedSymmetricAlgebra T).obj D).obj).functor
        { pt := colimit (AlgebraicGeometry.projectiveBundleGluingData (D.obj : T.Modules)).functor
          ι :=
            { app := fun U =>
                projectiveBundleChartFromRelProj D U ≫
                  colimit.ι (AlgebraicGeometry.projectiveBundleGluingData (D.obj : T.Modules)).functor ⟨U.1, U.2⟩
              naturality := fun U V i => by
                simpa using projectiveBundleChartFromRelProj_naturality D i } } =
      𝟙 (Scheme.Modules.projectiveBundle (D.obj : T.Modules)) := by
  let F : T.Modules := D.obj
  let c₂ : Cocone ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor :=
    { pt := colimit (projectiveBundleGluingData F).functor
      ι :=
        { app := fun U =>
            projectiveBundleChartFromRelProj D U ≫
              colimit.ι (projectiveBundleGluingData F).functor ⟨U.1, U.2⟩
          naturality := fun U V i => by
            simpa using projectiveBundleChartFromRelProj_naturality D i } }
  apply colimit.hom_ext
  intro U
  refine (colimit.ι_desc_assoc _ U _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (projectiveBundleChartToRelProj D U ≫ ·)
    (colimit.ι_desc c₂ (⟨U.1, U.2⟩ : T.AffineZariskiSite))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  have hcomp :
      projectiveBundleChartToRelProj D U ≫ projectiveBundleChartFromRelProj D ⟨U.1, U.2⟩ = 𝟙 _ := by
    have hid :
        (symmetricAlgebraSectionsGradedHomInv D U.1 U.2).comp
          (symmetricAlgebraSectionsGradedHom D U.1 U.2) = GradedRingHom.id _ := by
      apply GradedRingHom.ext
      intro x
      rw [GradedRingHom.comp_apply]
      exact (gradedSymmetricAlgebraSectionsEquiv D U.2).symm_apply_apply x
    exact (Proj.map_comp _ _ _ _).symm.trans
      ((Proj.map_congr hid _ (by simp)).trans Proj.map_id)
  exact (congrArg (· ≫ colimit.ι (projectiveBundleGluingData F).functor U) hcomp).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

end SchemeTautological

section SchemeTautological

variable {T : Scheme.{u}}

theorem projectiveBundleIsoRelativeProj_inv_hom_id (D : QuasicoherentSheaf T) :
    colimit.desc ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor
        { pt := colimit (projectiveBundleGluingData (D.obj : T.Modules)).functor
          ι :=
            { app := fun U =>
                projectiveBundleChartFromRelProj D U ≫
                  colimit.ι (projectiveBundleGluingData (D.obj : T.Modules)).functor ⟨U.1, U.2⟩
              naturality := fun U V i => by
                simpa using projectiveBundleChartFromRelProj_naturality D i } } ≫
      colimit.desc (projectiveBundleGluingData (D.obj : T.Modules)).functor
        { pt := colimit ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor
          ι :=
            { app := fun U =>
                projectiveBundleChartToRelProj D U ≫
                  colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor
                    ⟨U.1, U.2⟩
              naturality := fun U V i => by
                simpa using projectiveBundleChartToRelProj_naturality D i } } =
      𝟙 ((gradedSymmetricAlgebra T).obj D).obj.relativeProj := by
  let F : T.Modules := D.obj
  let c₂ : Cocone (projectiveBundleGluingData F).functor :=
    { pt := colimit ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor
      ι :=
        { app := fun U =>
            projectiveBundleChartToRelProj D U ≫
              colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor
                ⟨U.1, U.2⟩
          naturality := fun U V i => by
            simpa using projectiveBundleChartToRelProj_naturality D i } }
  apply colimit.hom_ext
  intro U
  refine (colimit.ι_desc_assoc _ U _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (projectiveBundleChartFromRelProj D U ≫ ·)
    (colimit.ι_desc c₂ (⟨U.1, U.2⟩ : T.affineOpens))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  have hcomp :
      projectiveBundleChartFromRelProj D U ≫ projectiveBundleChartToRelProj D ⟨U.1, U.2⟩ = 𝟙 _ := by
    have hid :
        (symmetricAlgebraSectionsGradedHom D U.1 U.2).comp
          (symmetricAlgebraSectionsGradedHomInv D U.1 U.2) = GradedRingHom.id _ := by
      apply GradedRingHom.ext
      intro x
      rw [GradedRingHom.comp_apply]
      exact (gradedSymmetricAlgebraSectionsEquiv D U.2).apply_symm_apply x
    exact (Proj.map_comp _ _ _ _).symm.trans
      ((Proj.map_congr hid _ (by simp)).trans Proj.map_id)
  exact (congrArg (· ≫ colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor U)
    hcomp).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

end SchemeTautological

section SchemeTautological

variable {T : Scheme.{u}}

/-- The canonical isomorphism over `T` between Hironaka's projective bundle `D.obj.projectiveBundle`
and TauCeti's relative `Proj` of `gradedSymmetricAlgebra D`. -/
def projectiveBundleIsoRelativeProj (D : QuasicoherentSheaf T) :
    Scheme.Modules.projectiveBundle (D.obj : T.Modules) ≅
      ((gradedSymmetricAlgebra T).obj D).obj.relativeProj where
  hom := colimit.desc (projectiveBundleGluingData (D.obj : T.Modules)).functor
    { pt := colimit ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor
      ι :=
        { app := fun U =>
            projectiveBundleChartToRelProj D U ≫
              colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor
                ⟨U.1, U.2⟩
          naturality := fun U V i => by
            simpa using projectiveBundleChartToRelProj_naturality D i } }
  inv := colimit.desc ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor
    { pt := colimit (projectiveBundleGluingData (D.obj : T.Modules)).functor
      ι :=
        { app := fun U =>
            projectiveBundleChartFromRelProj D U ≫
              colimit.ι (projectiveBundleGluingData (D.obj : T.Modules)).functor ⟨U.1, U.2⟩
          naturality := fun U V i => by
            simpa using projectiveBundleChartFromRelProj_naturality D i } }
  hom_inv_id := projectiveBundleIsoRelativeProj_hom_inv_id D
  inv_hom_id := projectiveBundleIsoRelativeProj_inv_hom_id D

end SchemeTautological

end HodgeAtoms.Stack
