module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

set_option backward.isDefEq.respectTransparency false in
/-- The scheme morphism induced by a chart arrow is etale: the underlying algebraic-space
map is etale by cancellation between the two chart maps, and this transports along the
chart isomorphisms. Step of `big_flat_small_chart_scheme_pullback_pushforward`. -/
@[blueprint "big_flat_small_chart_map_etale"]
theorem bigFlatSmallChartMapEtale
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    {A X : SchemeCharts(sliceExtension F)} (f : A ⟶ X) :
    Etale (AlgSpace.ofScheme.preimage (A.chart.inv ≫ f.hom.φ ≫ X.chart.hom)) := by
  have hφ : IsEtaleSpaceHom f.hom.φ :=
    isEtaleSpaceHom_of_stackMaps_repEtale f.hom.φ A.object.v X.object.v
      f.hom.iso A.object.isEtale X.object.isEtale
  have hf : yoneda.map (AlgSpace.ofScheme.preimage
        (A.chart.inv ≫ f.hom.φ ≫ X.chart.hom)) =
      A.chart.inv.hom ≫ f.hom.φ.hom ≫ X.chart.hom.hom := by
    have h := congrArg InducedCategory.Hom.hom
      (AlgSpace.ofScheme.map_preimage (A.chart.inv ≫ f.hom.φ ≫ X.chart.hom))
    rwa [AlgSpace.ofScheme_map_hom] at h
  have hHVS : HoldsViaSome @Etale
      (yoneda.map (AlgSpace.ofScheme.preimage
        (A.chart.inv ≫ f.hom.φ ≫ X.chart.hom))) := by
    obtain ⟨R, hR⟩ := ((isEtaleSpaceHom_iff _).1 hφ).2.2 X.U
      (CategoryTheory.Pseudofunctor.ofPresheafMap X.chart.inv.hom)
    obtain ⟨k, hk⟩ := SpaceRep.exists_isPullback
      (m := CategoryTheory.Pseudofunctor.ofPresheafMap f.hom.φ.hom) R
    have hk' : IsPullback k R.toBase f.hom.φ.hom X.chart.inv.hom := hk
    let e_inv : yoneda.obj X.U ⟶ X.object.V.obj := X.chart.inv.hom
    let e_hom : X.object.V.obj ⟶ yoneda.obj X.U := X.chart.hom.hom
    let e'_inv : yoneda.obj A.U ⟶ A.object.V.obj := A.chart.inv.hom
    let e'_hom : A.object.V.obj ⟶ yoneda.obj A.U := A.chart.hom.hom
    have hpb_f : IsPullback e'_inv
        (yoneda.map (AlgSpace.ofScheme.preimage
          (A.chart.inv ≫ f.hom.φ ≫ X.chart.hom))) f.hom.φ.hom e_inv := by
      have he_hi : e_hom ≫ e_inv = 𝟙 X.object.V.obj :=
        congrArg InducedCategory.Hom.hom X.chart.hom_inv_id
      have he_ih : e_inv ≫ e_hom = 𝟙 (yoneda.obj X.U) := by
        change X.chart.inv.hom ≫ X.chart.hom.hom = 𝟙 (AlgSpace.ofScheme.obj X.U).obj
        exact congrArg InducedCategory.Hom.hom X.chart.inv_hom_id
      have he'_hi : e'_hom ≫ e'_inv = 𝟙 A.object.V.obj :=
        congrArg InducedCategory.Hom.hom A.chart.hom_inv_id
      have he'_ih : e'_inv ≫ e'_hom = 𝟙 (yoneda.obj A.U) := by
        change A.chart.inv.hom ≫ A.chart.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A.U).obj
        exact congrArg InducedCategory.Hom.hom A.chart.inv_hom_id
      have hcomm : e'_inv ≫ f.hom.φ.hom =
          yoneda.map (AlgSpace.ofScheme.preimage
            (A.chart.inv ≫ f.hom.φ ≫ X.chart.hom)) ≫ e_inv := by
        rw [hf]
        calc e'_inv ≫ f.hom.φ.hom
            = e'_inv ≫ f.hom.φ.hom ≫ 𝟙 X.object.V.obj := by simp
          _ = e'_inv ≫ f.hom.φ.hom ≫ (e_hom ≫ e_inv) := by rw [he_hi]
          _ = (e'_inv ≫ f.hom.φ.hom ≫ e_hom) ≫ e_inv := by
              simp only [Category.assoc]
      have : IsIso e_inv := ⟨e_hom, he_ih, he_hi⟩
      have : IsIso e'_inv := ⟨e'_hom, he'_ih, he'_hi⟩
      exact IsPullback.of_horiz_isIso ⟨hcomm⟩
    let isoR : R.space ≅ yoneda.obj A.U := hk'.isoIsPullback _ _ hpb_f
    have hfac : isoR.inv ≫ R.toBase =
        yoneda.map (AlgSpace.ofScheme.preimage
          (A.chart.inv ≫ f.hom.φ ≫ X.chart.hom)) :=
      hk'.isoIsPullback_inv_snd _ _ hpb_f
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).1 hR
    refine (holdsViaSome_iff_exists _).2
      ⟨⟨π.U, π.a ≫ isoR.hom, π.isEtaleAtlas.comp_iso isoR⟩, ?_⟩
    have heq : (π.a ≫ isoR.hom) ≫
        yoneda.map (AlgSpace.ofScheme.preimage
          (A.chart.inv ≫ f.hom.φ ≫ X.chart.hom)) = π.a ≫ R.toBase := by
      rw [Category.assoc, ← hfac, Iso.hom_inv_id_assoc]
    show Etale (yoneda.preimage ((π.a ≫ isoR.hom) ≫
      yoneda.map (AlgSpace.ofScheme.preimage
        (A.chart.inv ≫ f.hom.φ ≫ X.chart.hom))))
    rw [heq]
    exact hπ
  exact (holdsViaSome_etale_iff_scheme_etale_component _).1 hHVS

end HodgeAtoms.Stack
