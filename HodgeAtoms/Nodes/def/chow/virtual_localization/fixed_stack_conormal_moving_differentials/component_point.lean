module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedInclusion
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedStack_isDM
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.moving_of_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.conormal_qc
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.equivariant
meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.representable_immersion_of_fibres
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.AffineScheme
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.torusFixedStage_chartTransport
import HodgeAtoms.Nodes.«def».stack_layer.separated_isom_of_diagonal
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.qs_diagonal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_dm_stack_to_stack_over_is_locally_of_finite_type_stack
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.slice_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import Mathlib.CategoryTheory.Monoidal.Mod
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.compare.api
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_point_factor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.charts_cover_component
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.fixed_stack_full
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.pullback_open_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory


/-- A point `z` of the fixed stack over a scheme `T` whose image in `X` lies at every point of `T`
in the image of the component comes from a point of the component. -/
theorem EquivariantFixedComponentData.exists_component_point {k : Type} [Field k] {r : ℕ}
    (D : EquivariantFixedComponentData k r) (T : Scheme.{0}) :
    letI := (torusReparametrizations_isFiltered D.torus.property).1
    ∀ (z : D.fixedStackPresentation.stackOver.X.toSchPseudofunctor.obj ⟨op T⟩),
      (∀ a : T, ∃ (K : Type) (_ : Field K) (w : Spec (CommRingCat.of K) ⟶ T)
        (y : D.fixedStack.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        a ∈ Set.range w ∧ Nonempty ((D.fixedInclusion.left.app ⟨op _⟩).toFunctor.obj y ≅
          (D.space.toStackOver.X.toSchPseudofunctor.map ⟨w.op⟩).toFunctor.obj
            ((D.fixedStackPresentation.toOriginalOver.left.app ⟨op T⟩).toFunctor.obj z))) →
      ∃ y : D.fixedStack.X.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty ((D.fixedInclusion.left.app ⟨op T⟩).toFunctor.obj y ≅
          (D.fixedStackPresentation.toOriginalOver.left.app ⟨op T⟩).toFunctor.obj z) := by
  letI := (torusReparametrizations_isFiltered D.torus.property).1
  intro z hz
  have hopen : representableOpenImmersion
      D.fixedStackPresentation.stackOver.X.toSchPseudofunctor
      D.fixedStack.X.toSchPseudofunctor D.inclusion.component.left :=
    isStackConnectedComponentInclusion_open D.inclusion.isComponent
  have hover : ∀ (V : Scheme.{0}) (y : D.fixedStack.X.toSchPseudofunctor.obj ⟨op V⟩),
      Nonempty ((D.fixedInclusion.left.app ⟨op V⟩).toFunctor.obj y ≅
        (D.fixedStackPresentation.toOriginalOver.left.app ⟨op V⟩).toFunctor.obj
          ((D.inclusion.component.left.app ⟨op V⟩).toFunctor.obj y)) := by
    intro V y
    exact ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp D.inclusion.overEvaluation
      ⟨op V⟩)).app y⟩
  have hnat : ∀ {V' V : Scheme.{0}} (w : V' ⟶ V)
      (x : D.fixedStackPresentation.stackOver.X.toSchPseudofunctor.obj ⟨op V⟩),
      Nonempty ((D.fixedStackPresentation.toOriginalOver.left.app ⟨op V'⟩).toFunctor.obj
          ((D.fixedStackPresentation.stackOver.X.toSchPseudofunctor.map ⟨w.op⟩).toFunctor.obj x) ≅
        (D.space.toStackOver.X.toSchPseudofunctor.map ⟨w.op⟩).toFunctor.obj
          ((D.fixedStackPresentation.toOriginalOver.left.app ⟨op V⟩).toFunctor.obj x)) := by
    intro V' V w x
    exact ⟨(Cat.Hom.toNatIso
      (D.fixedStackPresentation.toOriginalOver.left.naturality ⟨w.op⟩)).app x⟩
  let tz : StackInGroupoids.Hom (schemeStack T) D.fixedStackPresentation.stackOver.X :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T
      D.fixedStackPresentation.stackOver.X).inverse.obj z
  have htz_id : Nonempty (((tz.app ⟨op T⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 T)))) ≅ z) := by
    exact ⟨(TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T
      D.fixedStackPresentation.stackOver.X).counitIso.app z⟩
  have htz_w : ∀ {K : Type} [Field K] (w : Spec (CommRingCat.of K) ⟶ T),
      Nonempty (((tz.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk w))) ≅
        (D.fixedStackPresentation.stackOver.X.toSchPseudofunctor.map ⟨w.op⟩).toFunctor.obj z) := by
    intro K _ w
    exact ⟨eqToIso (Pseudofunctor.yonedaPullbackApp_toFunctor_obj
      D.fixedStackPresentation.stackOver.X.toSchPseudofunctor T z
      ⟨op (Spec (CommRingCat.of K))⟩ (ULift.up (Discrete.mk w)))⟩
  obtain ⟨U, emb, φ, hembopen, hφequiv, hφsnd, hφfst⟩ :=
    Stack.representableOpenImmersion_pullback_representation tz D.inclusion.component.left hopen
  have hembsurj : ∀ a : T, a ∈ Set.range emb := by
    intro a
    obtain ⟨K, hK, w, yK, ⟨b, hb⟩, ⟨eX⟩⟩ := hz a
    letI := hK
    haveI hff := D.fixedStack_full_faithful (Spec (CommRingCat.of K))
    haveI := hff.1
    haveI := hff.2
    obtain ⟨e1⟩ := hover (Spec (CommRingCat.of K)) yK
    obtain ⟨enat⟩ := hnat w z
    have eL : (D.fixedStackPresentation.toOriginalOver.left.app
        ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        ((D.inclusion.component.left.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj yK) ≅
      (D.fixedStackPresentation.toOriginalOver.left.app
        ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        ((D.fixedStackPresentation.stackOver.X.toSchPseudofunctor.map ⟨w.op⟩).toFunctor.obj z) :=
      e1.symm ≪≫ eX ≪≫ enat.symm
    have isoK := Functor.preimageIso
      (D.fixedStackPresentation.toOriginalOver.left.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
      eL
    obtain ⟨etzw⟩ := htz_w w
    let wpt : (twoFibreProductStack D.inclusion.component.left tz).toSchPseudofunctor.obj
        ⟨op (Spec (CommRingCat.of K))⟩ :=
      ⟨yK, ULift.up (Discrete.mk w), isoK ≪≫ etzw.symm⟩
    haveI : ((φ.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor).IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff φ).mp hφequiv _
    obtain ⟨uObj, ⟨eφ⟩⟩ := Functor.EssSurj.mem_essImage
      (F := (φ.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor) wpt
    obtain ⟨esnd⟩ := hφsnd
    have eS := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp esnd
      ⟨op (Spec (CommRingCat.of K))⟩)).app uObj
    have h1 := Pseudofunctor.ofPresheaf.eq_of_hom eS.hom
    have h2 := Pseudofunctor.ofPresheaf.eq_of_hom
      (((TauCeti.Stack.twoFiberProduct.snd.{0 + 1, 0} D.inclusion.component.left tz).app
        ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.map eφ.hom)
    let u : Spec (CommRingCat.of K) ⟶ U :=
      (Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of K)))) uObj
    have hwu : u ≫ emb = w := h1.symm.trans h2
    exact ⟨u b, by rw [← Scheme.Hom.comp_apply, hwu]; exact hb⟩
  haveI : IsOpenImmersion emb := hembopen
  let s : T ⟶ U := IsOpenImmersion.lift emb (𝟙 T) (by
    rintro a ⟨b, hb⟩
    rw [← hb]
    exact hembsurj b)
  have hsemb : s ≫ emb = 𝟙 T := IsOpenImmersion.lift_fac emb (𝟙 T) _
  have hembhs : emb ≫ s = 𝟙 U := by
    apply (cancel_mono emb).mp
    rw [Category.assoc, hsemb, Category.comp_id, Category.id_comp]
  let q : StackInGroupoids.Hom (schemeStack T) D.fixedStack.X :=
    (schemeStackMap s).vcomp (φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{0 + 1, 0}
      D.inclusion.component.left tz))
  refine ⟨(q.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))), ?_⟩
  have hcomp : Nonempty ((D.inclusion.component.left.app ⟨op T⟩).toFunctor.obj
      ((q.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅ z) := by
    obtain ⟨efst⟩ := hφfst
    obtain ⟨etzid⟩ := htz_id
    have eF : (((φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{0 + 1, 0}
          D.inclusion.component.left tz)).vcomp
        D.inclusion.component.left).app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk s)) ≅
      ((tz.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (s ≫ emb)))) :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp efst ⟨op T⟩)).app
        (ULift.up (Discrete.mk s))).symm
    have e1 : (D.inclusion.component.left.app ⟨op T⟩).toFunctor.obj
        ((q.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
      (((φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{0 + 1, 0}
          D.inclusion.component.left tz)).vcomp
        D.inclusion.component.left).app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk s)) :=
      (D.inclusion.component.left.app ⟨op T⟩).toFunctor.mapIso
        (((φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{0 + 1, 0}
          D.inclusion.component.left tz)).app ⟨op T⟩).toFunctor.mapIso
          (eqToIso (schemeStackMap_app_id s)))
    refine ⟨e1 ≪≫ eF ≪≫ ((tz.app ⟨op T⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hsemb))) ≪≫ etzid⟩
  obtain ⟨e1⟩ := hover T _
  obtain ⟨e2⟩ := hcomp
  exact ⟨e1 ≪≫ (D.fixedStackPresentation.toOriginalOver.left.app ⟨op T⟩).toFunctor.mapIso e2⟩

end HodgeAtoms
