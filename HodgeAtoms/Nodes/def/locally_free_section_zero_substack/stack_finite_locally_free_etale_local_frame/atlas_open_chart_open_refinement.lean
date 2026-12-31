module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.points.map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.def.stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pulling back an open cover of the scheme `U₀` along the morphism from a site object
to the chart over `U₀` refines any point of the site object by one of the restricted charts.
No surjectivity or Deligne-Mumford hypothesis on `p₀` or `Y` is used. -/
@[blueprint "atlas_open_chart_open_refinement"]
theorem atlasOpenChart_openRefinement {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (J : Type (u + 1)) (W : J → Scheme.{u}) (f : ∀ j, W j ⟶ U₀)
    (hf : ∀ j, IsOpenImmersion (f j))
    (hcov : ∀ t : U₀, ∃ j, ∃ w : W j, f j w = t)
    (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (g : Z ⟶ atlasOpenChart U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance))
    (z : Points Z.V.obj) :
    ∃ (j : J) (Z' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (e : Z' ⟶ Z)
      (k : Z' ⟶ atlasOpenChart U₀ p₀ hEt₀ (W j) (f j) (hf j))
      (z' : Points Z'.V.obj),
      Points.map (EtaleSiteHom.φ e).hom z' = z := by
  obtain ⟨Ua, a, ha⟩ := Z.V.property.exists_etaleAtlas
  obtain ⟨ua, hua⟩ := etaleAtlas_points_surjective a ha z
  obtain ⟨hUA, hhUA⟩ := atlasOpenChart_schemeMap U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance)
    (a ≫ (EtaleSiteHom.φ g).hom)
  obtain ⟨j, w, hw⟩ := hcov (hUA ua)
  haveI : IsOpenImmersion (f j) := hf j
  let Vopen : Ua.Opens := hUA ⁻¹ᵁ (f j).opensRange
  have hua_mem : ua ∈ Vopen := by
    rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_opensRange]
    exact ⟨w, hw⟩
  let U' : Scheme.{u} := Vopen.toScheme
  let iU : U' ⟶ Ua := Vopen.ι
  have hrange : Set.range ⇑(iU ≫ hUA) ⊆ Set.range ⇑(f j) := by
    rintro _ ⟨x', rfl⟩
    have hx' : iU x' ∈ Vopen := x'.2
    have hmem := (Scheme.Hom.mem_preimage hUA).1 hx'
    rw [Scheme.Hom.mem_opensRange] at hmem
    obtain ⟨w', hw'⟩ := hmem
    exact ⟨w', hw'⟩
  let liftW : U' ⟶ W j := IsOpenImmersion.lift (f j) (iU ≫ hUA) hrange
  have hlift : liftW ≫ f j = iU ≫ hUA := IsOpenImmersion.lift_fac _ _ _
  let ua' : U' := ⟨ua, hua_mem⟩
  let c : atlasOpenChart U₀ p₀ hEt₀ (W j) (f j) (hf j) ⟶
      atlasOpenChart U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance) :=
    atlasOpenChartHom U₀ p₀ hEt₀ (f j) (by rw [Category.comp_id])
  let φatlas : AlgSpace.ofScheme.obj Ua ⟶ Z.V := ObjectProperty.homMk a
  have hφatlas_hom : φatlas.hom = a := rfl
  let φe : AlgSpace.ofScheme.obj U' ⟶ Z.V := AlgSpace.ofScheme.map iU ≫ φatlas
  have hφe_hom : φe.hom = yoneda.map iU ≫ a := by
    have hcomp : φe.hom = (AlgSpace.ofScheme.map iU).hom ≫ φatlas.hom := rfl
    rw [hcomp, hφatlas_hom, AlgSpace.ofScheme_map_hom]
    rfl
  haveI : IsOpenImmersion Vopen.ι := inferInstance
  have he_iU : IsEtaleSpaceHom (AlgSpace.ofScheme.map iU) :=
    (schemeYoneda_morphism_isEtale_iff Ua U' iU).1 (by infer_instance)
  have he_atlas : IsEtaleSpaceHom φatlas :=
    isEtaleSpaceHom_of_etaleAtlas φatlas (by rw [hφatlas_hom]; exact ha)
  have he_e : IsEtaleSpaceHom φe := isEtaleSpaceHom_comp _ _ he_iU he_atlas
  let v' : (ofAlgSpace (AlgSpace.ofScheme.obj U')).toSchPseudofunctor ⟶
      Y.toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap φe.hom ≫
      (Z.v : (ofAlgSpace Z.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
  have hv' : IsRepresentableWith (HoldsViaSome @Etale) v' :=
    compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff φe).1 he_e) Z.isEtale
  let e : (⟨AlgSpace.ofScheme.obj U', v', hv'⟩ :
      AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) ⟶ Z :=
    ⟨φe, Iso.refl _⟩
  let πalg : (⟨AlgSpace.ofScheme.obj U', v', hv'⟩ :
        AlgebraicSpaceEtaleObject Y.toSchPseudofunctor).V ⟶
      (atlasOpenChart U₀ p₀ hEt₀ (W j) (f j) (hf j)).V :=
    AlgSpace.ofScheme.map liftW ≫
      eqToHom (atlasOpenChart_V U₀ p₀ hEt₀ (W j) (f j) (hf j)).symm
  have hfactor : EtaleSiteHom.φ (e ≫ g) = πalg ≫ EtaleSiteHom.φ c := by
    have hhUA' : φatlas ≫ EtaleSiteHom.φ g =
        AlgSpace.ofScheme.map hUA ≫
          eqToHom (atlasOpenChart_V U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance)).symm := by
      have hmk : φatlas ≫ EtaleSiteHom.φ g =
          ObjectProperty.homMk (a ≫ (EtaleSiteHom.φ g).hom) := by
        apply ObjectProperty.hom_ext
        rfl
      rw [hmk, hhUA]
    have hc : EtaleSiteHom.φ c =
        eqToHom (atlasOpenChart_V U₀ p₀ hEt₀ (W j) (f j) (hf j)) ≫
          AlgSpace.ofScheme.map (f j) ≫
          eqToHom (atlasOpenChart_V U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance)).symm :=
      atlasOpenChartHom_φ U₀ p₀ hEt₀ (f j) (by rw [Category.comp_id])
    have hφcomp : EtaleSiteHom.φ (e ≫ g) = φe ≫ EtaleSiteHom.φ g := rfl
    rw [hφcomp, hc]
    show (AlgSpace.ofScheme.map iU ≫ φatlas) ≫ EtaleSiteHom.φ g =
      (AlgSpace.ofScheme.map liftW ≫
        eqToHom (atlasOpenChart_V U₀ p₀ hEt₀ (W j) (f j) (hf j)).symm) ≫
        (eqToHom (atlasOpenChart_V U₀ p₀ hEt₀ (W j) (f j) (hf j)) ≫
          AlgSpace.ofScheme.map (f j) ≫
          eqToHom (atlasOpenChart_V U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance)).symm)
    simp only [Category.assoc]
    rw [hhUA', ← Category.assoc (AlgSpace.ofScheme.map iU) (AlgSpace.ofScheme.map hUA) _,
      ← AlgSpace.ofScheme.map_comp, ← hlift, AlgSpace.ofScheme.map_comp]
    simp
  obtain ⟨k, _hk⟩ := atlasOpenChart_exists_hom_of_factors U₀ p₀ hEt₀
    (⟨AlgSpace.ofScheme.obj U', v', hv'⟩ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    πalg (e ≫ g) c hfactor
  have hpt : ∀ {A B : Scheme.{u}} (f' : A ⟶ B) (a0 : A),
      Points.map (yoneda.map f') (schemePoint A a0) = schemePoint B (f' a0) := by
    intro A B f' a0
    simp only [schemePoint, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (A.residueField a0), ⟨A.residueField a0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (f'.residueFieldMap a0), ?_⟩
    simpa using (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f' a0).symm
  refine ⟨j, ⟨AlgSpace.ofScheme.obj U', v', hv'⟩, e, k, schemePoint U' ua', ?_⟩
  show Points.map φe.hom (schemePoint U' ua') = z
  rw [hφe_hom]
  erw [pointsMap_comp, hpt iU ua']
  have hiUa' : iU ua' = ua := rfl
  rw [hiUa']
  exact hua

end HodgeAtoms.Stack
