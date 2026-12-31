module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite

import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_scheme_family_local_lifting
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Generator case of `chartRealization_glueUnique_chartCover`: a presieve on a scheme object
whose image in the small étale site is an étale covering presieve refines to a small family
of its arrows whose induced scheme-chart maps cover the chart scheme in the fppf topology. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_chart_cover_generator"]
theorem chartRealization_glueUnique_chartCover_generator (S : SchPseudofunctor.{u})
    (A : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object))
    (R : Presieve A)
    (hR : R ∈ (Precoverage.comap
      (inducedFunctor (fun A : SchemeChartEtaleObjectData S => A.object))
      (etalePrecoverage S)) A) :
    ∃ (ι : Type u)
      (C : ι → InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun A : SchemeChartEtaleObjectData S => A.object))
      (c : ∀ i, C i ⟶ A)
      (g : ∀ i, (C i).U ⟶ A.U),
      (∀ i, R (c i)) ∧
      (∀ i, g i = AlgSpace.ofScheme.preimage
        ((C i).chart.inv ≫ (c i).hom.φ ≫ A.chart.hom)) ∧
      (∀ (T₀ : Scheme.{u}) (b : (T₀ ⟶ A.U)),
        (⨆ i, Presheaf.imageSieve (yoneda.map (g i)) b) ∈ Scheme.fppfTopology T₀) := by
  classical
  let F := inducedFunctor (fun B : SchemeChartEtaleObjectData S => B.object)
  have hmem : R.map F ∈ etalePrecoverage S (F.obj A) := hR
  obtain ⟨hEt, hSurj⟩ := (etalePrecoverage_mem_iff (R.map F)).mp hmem
  have isoEtale {X Y : AlgSpace.{u}} (i : X ≅ Y) : IsEtaleSpaceHom i.hom := by
    refine isEtaleSpaceHom_of_isPullback i.hom (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ i.inv.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  have schemePoint_surj (T : Scheme.{u}) (p : Points (yoneda.obj T)) :
      ∃ x : T, schemePoint T x = p := by
    refine Points.ind (fun fp => ?_) p
    obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
    let _ := hK.toField
    let e : fp.S ≅ Spec (CommRingCat.of K) := e
    let s0 : fp.S := e.inv default
    let φ : fp.S ⟶ T := fp.x
    refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
      ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
  have hex : ∀ x : A.U,
      ∃ (C : InducedCategory (AlgebraicSpaceEtaleObject S)
          (fun B : SchemeChartEtaleObjectData S => B.object))
        (c : C ⟶ A) (_ : R c) (y : Points C.object.V.obj),
        Points.map c.hom.φ.hom y =
          Points.map A.chart.inv.hom (schemePoint A.U x) := by
    intro x
    let px : Points A.object.V.obj :=
      Points.map A.chart.inv.hom (schemePoint A.U x)
    obtain ⟨W, f, hf, y, hy⟩ := hSurj px
    obtain ⟨Z, hZ, u, hu, heq⟩ := (Presieve.map_iff (F := F)).mp hf
    subst hZ
    rw [eqToHom_refl, Category.id_comp] at heq
    subst heq
    exact ⟨Z, u, hu, y, hy⟩
  choose C c hc y hy using hex
  let g : ∀ x : A.U, (C x).U ⟶ A.U := fun x =>
    AlgSpace.ofScheme.preimage ((C x).chart.inv ≫ (c x).hom.φ ≫ A.chart.hom)
  have hmap : ∀ x : A.U,
      AlgSpace.ofScheme.map (g x) =
        (C x).chart.inv ≫ (c x).hom.φ ≫ A.chart.hom :=
    fun x => AlgSpace.ofScheme.map_preimage
      ((C x).chart.inv ≫ (c x).hom.φ ≫ A.chart.hom)
  have hEtG : ∀ x : A.U, IsEtaleSpaceHom (AlgSpace.ofScheme.map (g x)) := by
    intro x
    have hφ : IsEtaleSpaceHom (c x).hom.φ :=
      hEt (c x).hom (Presieve.map_map (F := F) (hc x))
    rw [hmap x]
    exact isEtaleSpaceHom_comp (C x).chart.inv ((c x).hom.φ ≫ A.chart.hom)
      (by simpa [Iso.symm_hom] using isoEtale (C x).chart.symm)
      (isEtaleSpaceHom_comp (c x).hom.φ A.chart.hom hφ (isoEtale A.chart))
  have hRep : ∀ x : A.U,
      (AlgSpace.ofScheme.obj (C x).U).obj.IsRepresentable := by
    intro x
    change (yoneda.obj (C x).U).IsRepresentable
    infer_instance
  have hSurjG : ∀ p : Points (AlgSpace.ofScheme.obj A.U).obj,
      ∃ x : A.U, ∃ z : Points (AlgSpace.ofScheme.obj (C x).U).obj,
        Points.map (AlgSpace.ofScheme.map (g x)).hom z = p := by
    intro p
    obtain ⟨x, hx⟩ := schemePoint_surj A.U p
    refine ⟨x, Points.map (C x).chart.hom.hom (y x), ?_⟩
    rw [← hx]
    have hhom : (AlgSpace.ofScheme.map (g x)).hom =
        ((C x).chart.inv ≫ (c x).hom.φ ≫ A.chart.hom).hom :=
      congrArg (fun φ => φ.hom) (hmap x)
    rw [hhom]
    have hcomp : ((C x).chart.inv ≫ (c x).hom.φ ≫ A.chart.hom).hom =
        (C x).chart.inv.hom ≫ (c x).hom.φ.hom ≫ A.chart.hom.hom := rfl
    rw [hcomp, pointsMap_comp, pointsMap_comp]
    have hcancel : Points.map (C x).chart.inv.hom
        (Points.map (C x).chart.hom.hom (y x)) = y x := by
      rw [← pointsMap_comp]
      have hii : (C x).chart.hom.hom ≫ (C x).chart.inv.hom = 𝟙 _ := by
        simp
      rw [hii, pointsMap_id]
    rw [hcancel, hy x]
    have hround :=
      pointsMap_comp A.chart.inv.hom A.chart.hom.hom (schemePoint A.U x)
    have hii : A.chart.inv.hom ≫ A.chart.hom.hom = 𝟙 _ := by
      simp
    exact (hround).symm.trans <|
      (congrArg (fun φ => Points.map φ (schemePoint A.U x)) hii).trans <|
      pointsMap_id _ (schemePoint A.U x)
  refine ⟨↥A.U, C, c, g, hc, fun _ => rfl, fun T₀ b => ?_⟩
  exact etaleSchemeFamily_localLifting
      (fun x => AlgSpace.ofScheme.obj (C x).U)
      (fun x => AlgSpace.ofScheme.map (g x))
      hRep hEtG hSurjG T₀ b

end HodgeAtoms.Stack
