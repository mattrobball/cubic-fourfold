module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_properties
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_vector_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_lift_equiv
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_cell
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_lift_equiv
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_fields
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeOpenClosedComplement

/-- A closed immersion of schemes induces a closed immersion of their scheme stacks. -/
theorem schemeStackMap_isClosedImmersion {Z E : Scheme.{u}} (f : Z ⟶ E)
    [AlgebraicGeometry.IsClosedImmersion f] :
    HodgeAtoms.Stack.IsClosedImmersion (X := schemeStack Z) (Y := schemeStack E) (schemeStackMap f) := by
  refine ⟨(schemeStack Z).isGroupoid, (schemeStack E).isGroupoid, fun T t => ?_⟩
  let tSch : T ⟶ E := ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩).down.as
  let PB := pullback f tSch
  let fstPB : PB ⟶ Z := pullback.fst f tSch
  let sndPB : PB ⟶ T := pullback.snd f tSch
  have hPB_cl : AlgebraicGeometry.IsClosedImmersion sndPB := inferInstance
  have ht_eq : ∀ (W : Scheme.{u}) (g : W ⟶ T),
      ((t.app ⟨op W⟩).toFunctor.obj ⟨⟨g⟩⟩).down.as = g ≫ tSch := fun W g => by
    have hnat := (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).hom.app ⟨⟨𝟙 T⟩⟩
    have h1 := Discrete.eq_of_hom hnat
    change ((t.app ⟨op W⟩).toFunctor.obj ⟨⟨g ≫ 𝟙 T⟩⟩).down.as = g ≫ tSch at h1
    simpa [Category.comp_id] using h1
  let R : SpaceRep (schemeStackMap f) t :=
    { space := yoneda.obj PB
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj PB
      equiv := fun W =>
        { obj := fun x =>
            { fst := ⟨⟨x.down.as ≫ fstPB⟩⟩
              snd := ⟨⟨x.down.as ≫ sndPB⟩⟩
              iso := discreteCat_iso_of_eq (by
                change (x.down.as ≫ fstPB) ≫ f = ((t.app ⟨W⟩).toFunctor.obj ⟨⟨x.down.as ≫ sndPB⟩⟩).down.as
                rw [ht_eq, Category.assoc, pullback.condition, ← Category.assoc]) }
          map := fun {x y} φ =>
            have h := Discrete.eq_of_hom φ
            eqToHom (by
              cases x with | up x => cases y with | up y =>
              cases x; cases y; subst h; rfl)
          map_id := fun _ => rfl
          map_comp := fun {x y z} φ ψ => by
            have h1 := Discrete.eq_of_hom φ; have h2 := Discrete.eq_of_hom ψ
            cases x with | up x => cases y with | up y => cases z with | up z =>
            cases x; cases y; cases z; subst h1; subst h2; simp }
      isEquivalence := fun W => by
        let fwd : ULift.{u + 1} (Discrete (W.unop ⟶ PB)) ⥤
            Limits.CategoricalPullback ((schemeStackMap f).app ⟨W⟩).toFunctor (t.app ⟨W⟩).toFunctor :=
          { obj := fun x =>
              { fst := ⟨⟨x.down.as ≫ fstPB⟩⟩
                snd := ⟨⟨x.down.as ≫ sndPB⟩⟩
                iso := discreteCat_iso_of_eq (by
                  change (x.down.as ≫ fstPB) ≫ f = ((t.app ⟨W⟩).toFunctor.obj ⟨⟨x.down.as ≫ sndPB⟩⟩).down.as
                  rw [ht_eq, Category.assoc, pullback.condition, ← Category.assoc]) }
            map := fun {x y} φ =>
              have h := Discrete.eq_of_hom φ
              eqToHom (by
                cases x with | up x => cases y with | up y =>
                cases x; cases y; subst h; rfl)
            map_id := fun _ => rfl
            map_comp := fun {x y z} φ ψ => by
              have h1 := Discrete.eq_of_hom φ; have h2 := Discrete.eq_of_hom ψ
              cases x with | up x => cases y with | up y => cases z with | up z =>
              cases x; cases y; cases z; subst h1; subst h2; simp }
        let bwd : Limits.CategoricalPullback ((schemeStackMap f).app ⟨W⟩).toFunctor (t.app ⟨W⟩).toFunctor ⥤
            ULift.{u + 1} (Discrete (W.unop ⟶ PB)) :=
          { obj := fun z =>
              ULift.up (Discrete.mk (pullback.lift z.fst.down.as z.snd.down.as (by
                have h := Discrete.eq_of_hom z.iso.hom
                change z.fst.down.as ≫ f = ((t.app ⟨W⟩).toFunctor.obj z.snd).down.as at h
                exact h.trans (ht_eq W.unop z.snd.down.as))))
            map := fun {z₁ z₂} φ =>
              discreteCat_hom_of_eq (by
                apply pullback.hom_ext
                · simp [Discrete.eq_of_hom φ.fst]
                · simp [Discrete.eq_of_hom φ.snd])
            map_id := fun _ => Discrete.hom_eq
            map_comp := fun _ _ => Discrete.hom_eq }
        refine (CategoryTheory.Equivalence.mk fwd bwd
          (NatIso.ofComponents (fun x =>
            let h := discreteCat_hom_of_eq (show x.down.as =
                pullback.lift (x.down.as ≫ fstPB) (x.down.as ≫ sndPB) _ by
              apply pullback.hom_ext <;> simp [fstPB, sndPB])
            { hom := h, inv := discreteCat_hom_of_eq (Discrete.eq_of_hom h).symm,
              hom_inv_id := Discrete.hom_eq, inv_hom_id := Discrete.hom_eq })
            (fun _ => Discrete.hom_eq))
          (NatIso.ofComponents (fun z =>
            { hom := ⟨discreteCat_hom_of_eq (pullback.lift_fst _ _ _),
                discreteCat_hom_of_eq (pullback.lift_snd _ _ _), Discrete.hom_eq⟩
              inv := ⟨discreteCat_hom_of_eq (pullback.lift_fst _ _ _).symm,
                discreteCat_hom_of_eq (pullback.lift_snd _ _ _).symm, Discrete.hom_eq⟩
              hom_inv_id := by
                apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq
              inv_hom_id := by
                apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq })
            (fun _ => by
              apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq))).isEquivalence_functor
      naturality := fun {W₁ W₂} u => NatIso.ofComponents
        (fun x =>
          { hom := ⟨discreteCat_hom_of_eq (Category.assoc u.unop x.down.as fstPB),
              discreteCat_hom_of_eq (Category.assoc u.unop x.down.as sndPB),
              Discrete.hom_eq⟩
            inv := ⟨discreteCat_hom_of_eq (Category.assoc u.unop x.down.as fstPB).symm,
              discreteCat_hom_of_eq (Category.assoc u.unop x.down.as sndPB).symm,
              Discrete.hom_eq⟩
            hom_inv_id := by
              apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq
            inv_hom_id := by
              apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq })
        (fun _ => by
          apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq) }
  refine ⟨R, ?_⟩
  have hbase : R.toBase = yoneda.map sndPB := by
    ext W x; rfl
  rw [hbase]
  exact MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion) (F := yoneda) hPB_cl

/-- Given an open immersion of schemes `ι_Ω : Ω ⟶ E`, construct the reduced complementary closed
subscheme `ι_Z : Z ⟶ E` and its closed substack `Z_sch : ClosedSubstack (schemeStack E)`, whose
test objects are exactly maps factoring through `ι_Z` and whose open complement test objects are
exactly maps factoring through `ι_Ω`. -/
theorem openImmersion_complement_closedSubstack {Ω E : Scheme.{u}}
    (ι_Ω : Ω ⟶ E) [hΩ : IsOpenImmersion ι_Ω] :
    ∃ (Z : Scheme.{u}) (ι_Z : Z ⟶ E) (_ : AlgebraicGeometry.IsClosedImmersion ι_Z)
      (Z_sch : ClosedSubstack (schemeStack E)),
      Set.range ι_Z = (Set.range ι_Ω)ᶜ ∧
      (∀ (T : Scheme.{u}) (g : T ⟶ E),
        Z_sch.objects.prop ⟨op T⟩ ⟨⟨g⟩⟩ ↔ ∃ u : T ⟶ Z, u ≫ ι_Z = g) ∧
      (∀ (T : Scheme.{u}) (g : T ⟶ E),
        (Z_sch.openComplementObjects (schemeStack E)).prop ⟨op T⟩ ⟨⟨g⟩⟩ ↔
          ∃ u : T ⟶ Ω, u ≫ ι_Ω = g) := by
  let Z_closed : TopologicalSpace.Closeds E := ⟨(Set.range ι_Ω)ᶜ, hΩ.isOpen_range.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z_closed
  let Z : Scheme.{u} := I.subscheme
  let ι_Z : Z ⟶ E := I.subschemeι
  have hcl : AlgebraicGeometry.IsClosedImmersion ι_Z := inferInstance
  have hrange : Set.range ι_Z = (Set.range ι_Ω)ᶜ := by
    change Set.range I.subschemeι = (Set.range ι_Ω)ᶜ
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨Z_sch, hZ_eq⟩ :=
    HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_effectivity_saturated_image_closed_substack
      (schemeStackMap ι_Z) (schemeStackMap_isClosedImmersion ι_Z)
  have hZ_iff : ∀ (T : Scheme.{u}) (g : T ⟶ E),
      Z_sch.objects.prop ⟨op T⟩ ⟨⟨g⟩⟩ ↔ ∃ u : T ⟶ Z, u ≫ ι_Z = g := by
    intro T g
    let gObj : (schemeStack E).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨g⟩⟩
    have h1 : Z_sch.objects.prop ⟨op T⟩ gObj = (saturatedImage (schemeStackMap ι_Z)).prop ⟨op T⟩ gObj :=
      congrFun (congrFun (congrArg Pseudofunctor.ObjectProperty.prop hZ_eq) ⟨op T⟩) gObj
    refine (iff_of_eq h1).trans ((saturatedImage_prop_iff (schemeStackMap ι_Z) ⟨op T⟩ gObj).trans ?_)
    constructor
    · rintro ⟨⟨⟨u⟩⟩, ⟨e⟩⟩
      exact ⟨u, Discrete.eq_of_hom e.hom⟩
    · rintro ⟨u, hu⟩
      exact ⟨⟨⟨u⟩⟩, ⟨discreteCat_iso_of_eq hu⟩⟩
  refine ⟨Z, ι_Z, hcl, Z_sch, hrange, hZ_iff, fun T g => ?_⟩
  constructor
  · intro hopen
    have hsub : Set.range g ⊆ Set.range ι_Ω := by
      rintro _ ⟨x, rfl⟩
      by_contra hnot
      let K := T.residueField x
      let p : Spec (.of K) ⟶ T := T.fromSpecResidueField x
      have hpg_range : Set.range (p ≫ g) ⊆ (Z_closed : Set E) := by
        rintro _ ⟨y, rfl⟩
        have hy : y = default := Subsingleton.elim y default
        subst hy
        have hpx : p default = x := T.fromSpecResidueField_apply x default
        change g (p default) ∈ (Set.range ι_Ω)ᶜ
        rw [hpx]
        exact hnot
      have hker : ι_Z.ker ≤ (p ≫ g).ker := by
        change I.subschemeι.ker ≤ (p ≫ g).ker
        rw [Scheme.IdealSheafData.ker_subschemeι]
        refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U s hs => ?_
        rw [RingHom.mem_ker]
        apply AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot
        rw [← Scheme.preimage_basicOpen]
        refine TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
        have hmemZ : (p ≫ g) y ∈ (I.support : Set E) := by
          rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
          exact hpg_range ⟨y, rfl⟩
        have hmemU : (p ≫ g) y ∈ (U : Set E) := E.basicOpen_le s hy
        have hzl : (p ≫ g) y ∈ E.zeroLocus (U := U.val) (I.ideal U) :=
          ((Set.ext_iff.mp (Scheme.IdealSheafData.coe_support_inter I U) ((p ≫ g) y)).mp
            ⟨hmemZ, hmemU⟩).1
        simp only [Scheme.mem_zeroLocus_iff, SetLike.mem_coe] at hzl
        exact hzl s hs hy
      let u := AlgebraicGeometry.IsClosedImmersion.lift ι_Z (p ≫ g) hker
      have hu : u ≫ ι_Z = p ≫ g := AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
      exact hopen K p ((hZ_iff (Spec (.of K)) (p ≫ g)).mpr ⟨u, hu⟩)
    exact ⟨IsOpenImmersion.lift ι_Ω g hsub, IsOpenImmersion.lift_fac ι_Ω g hsub⟩
  · rintro ⟨u, rfl⟩ K _ p hZ
    obtain ⟨w, hw⟩ := (hZ_iff (Spec (.of K)) (p ≫ u ≫ ι_Ω)).mp hZ
    let pt : (Spec (.of K) : Scheme.{u}) := default
    have h1 : (p ≫ u ≫ ι_Ω) pt ∈ Set.range ι_Z := ⟨w pt, congrArg (fun f : Spec (.of K) ⟶ E => f pt) hw⟩
    rw [hrange] at h1
    exact h1 ⟨(p ≫ u) pt, rfl⟩

end SchemeOpenClosedComplement


end HodgeAtoms.Stack
