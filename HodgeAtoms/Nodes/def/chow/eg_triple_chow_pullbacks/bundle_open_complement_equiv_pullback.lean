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

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section OpenComplementPullbackEquiv

/-- Generic pullback-subscheme comparison: for any monomorphism `ι : W_ab ⟶ E_ab` and object
property `P` on `V_E` characterized by `φ(v)` factoring through `ι`, the 2-fibre product
`Y ×_{B_a} W_ab` is fibrewise equivalent to `P.fullsubcategory` compatibly with the projection
to `Y`. -/
lemma subscheme_pullback_equiv_fullsubcategory
    {S : Scheme.{u}} {Y V_E : StackOver S} {B_a : Over S}
    (π_E : StackOver.Hom V_E Y)
    (ψ_Ba : StackOver.Hom Y (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))))
    {E_ab W_ab : Scheme.{u}}
    (π_Eab : E_ab ⟶ B_a.left)
    (iW : W_ab ⟶ E_ab) [Mono iW]
    (φ : StackInGroupoids.Hom V_E.X (schemeStack E_ab))
    (θ : @Iso (V_E.X.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))).X.toSchPseudofunctor) _
      (π_E.left.vcomp ψ_Ba.left) (φ.vcomp (schemeStackMap π_Eab)))
    (hCart : ∀ T : Scheme.{u},
      ((twoFibreProductLift.{u, u + 1} ψ_Ba.left (schemeStackMap π_Eab) π_E.left φ θ).app
        ⟨op T⟩).toFunctor.IsEquivalence)
    (P : V_E.X.toSchPseudofunctor.ObjectProperty) [P.IsClosedUnderMapObj]
    (hP_iff : ∀ (T : Scheme.{u}) (v : V_E.X.toSchPseudofunctor.obj ⟨op T⟩),
      P.prop ⟨op T⟩ v ↔ ∃ u : T ⟶ W_ab, u ≫ iW = ((φ.app ⟨op T⟩).toFunctor.obj v).down.as) :
    let hW_to_Ba : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map ((iW ≫ π_Eab) ≫ B_a.hom))))
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))) :=
      StackOver.Hom.mk' (schemeStackMap (iW ≫ π_Eab)) (fun T x => by
        change (pt (yoneda.obj W_ab) x ≫ (iW ≫ π_Eab)) ≫ B_a.hom =
          pt (yoneda.obj W_ab) x ≫ ((iW ≫ π_Eab) ≫ B_a.hom)
        rw [Category.assoc])
    ∃ e_left : (StackOver.twoFibreProduct ψ_Ba hW_to_Ba).X.toSchPseudofunctor ⟶ P.fullsubcategory,
      (∀ T : Scheme.{u}, (e_left.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (e_left ≫ P.ι ≫ π_E.left ≅ (StackOver.twoFibreProductFst ψ_Ba hW_to_Ba).left) := by
  intro hW_to_Ba
  let hE_to_Ba : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (π_Eab ≫ B_a.hom))))
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))) :=
    StackOver.Hom.mk' (schemeStackMap π_Eab) (fun T x => by
      change (pt (yoneda.obj E_ab) x ≫ π_Eab) ≫ B_a.hom = pt (yoneda.obj E_ab) x ≫ (π_Eab ≫ B_a.hom)
      rw [Category.assoc])
  let L := twoFibreProductLift.{u, u + 1} ψ_Ba.left (schemeStackMap π_Eab) π_E.left φ θ
  have hL_inst : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (L.app b).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => hCart T
  let EL := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ L hL_inst
  let hcomp_W : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack W_ab).toSchPseudofunctor) (G := (schemeStack B_a.left).toSchPseudofunctor))
      (schemeStackMap (iW ≫ π_Eab)) ((schemeStackMap iW).vcomp (schemeStackMap π_Eab)) :=
    strongTrans_iso_of_schemeStack (Over.mk ((iW ≫ π_Eab) ≫ B_a.hom))
      (schemeStackMap (iW ≫ π_Eab)) ((schemeStackMap iW).vcomp (schemeStackMap π_Eab))
      (discreteCat_iso_of_eq (Category.assoc (𝟙 W_ab) iW π_Eab).symm)
  let sndW : (StackOver.twoFibreProduct ψ_Ba hW_to_Ba).X.toSchPseudofunctor ⟶
      (schemeStack W_ab).toSchPseudofunctor :=
    (StackOver.twoFibreProductSnd ψ_Ba hW_to_Ba).left
  let mapW : (StackOver.twoFibreProduct ψ_Ba hW_to_Ba).X.toSchPseudofunctor ⟶
      (StackOver.twoFibreProduct ψ_Ba hE_to_Ba).X.toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1} ψ_Ba.left (schemeStackMap π_Eab)
      (StackOver.twoFibreProductFst ψ_Ba hW_to_Ba).left
      (sndW ≫ schemeStackMap iW)
      (twoFibreProductComm.{u, u + 1} ψ_Ba.left (schemeStackMap (iW ≫ π_Eab)) ≪≫
        Bicategory.whiskerLeftIso sndW hcomp_W ≪≫
        (α_ sndW (schemeStackMap iW) (schemeStackMap π_Eab)).symm)
  let toV_W : (StackOver.twoFibreProduct ψ_Ba hW_to_Ba).X.toSchPseudofunctor ⟶
      V_E.X.toSchPseudofunctor := mapW ≫ EL.inv
  have htoV_W_mem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (StackOver.twoFibreProduct ψ_Ba hW_to_Ba).X.toSchPseudofunctor.obj T),
      P.prop T ((toV_W.app T).toFunctor.obj x) := by
    intro ⟨⟨T⟩⟩ x
    rw [hP_iff]
    let cIso := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp EL.counit ⟨op T⟩)).app
      ((mapW.app ⟨op T⟩).toFunctor.obj x)
    have hsnd : ((L.app ⟨op T⟩).toFunctor.obj ((toV_W.app ⟨op T⟩).toFunctor.obj x)).snd.down.as =
        ((mapW.app ⟨op T⟩).toFunctor.obj x).snd.down.as :=
      Discrete.eq_of_hom cIso.hom.snd
    exact ⟨x.snd.down.as, hsnd.symm⟩
  let e_left : (StackOver.twoFibreProduct ψ_Ba hW_to_Ba).X.toSchPseudofunctor ⟶ P.fullsubcategory :=
    fullsubcategoryLift P toV_W htoV_W_mem
  let e_j_iso : e_left ≫ P.ι ≅ toV_W := fullsubcategoryLift_comp_ι_iso P toV_W htoV_W_mem
  let cell_πE : toV_W ≫ π_E.left ≅ (StackOver.twoFibreProductFst ψ_Ba hW_to_Ba).left :=
    (α_ mapW EL.inv π_E.left) ≪≫
      Bicategory.whiskerLeftIso mapW
        (Bicategory.whiskerLeftIso EL.inv
          (twoFibreProductLift_fstIso.{u, u + 1} ψ_Ba.left (schemeStackMap π_Eab) π_E.left φ θ).symm ≪≫
          (α_ EL.inv L _).symm ≪≫
          Bicategory.whiskerRightIso EL.counit _ ≪≫ Bicategory.leftUnitor _) ≪≫
      twoFibreProductLift_fstIso.{u, u + 1} ψ_Ba.left (schemeStackMap π_Eab) _ _ _
  refine ⟨e_left, ?_, ⟨(α_ e_left P.ι π_E.left).symm ≪≫ Bicategory.whiskerRightIso e_j_iso π_E.left ≪≫ cell_πE⟩⟩
  intro T
  let bT : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op T⟩
  have hELinv : (EL.inv.app bT).toFunctor.IsEquivalence :=
    strongTrans_equiv_inv_isEquiv EL bT
  have hmapW_full : (mapW.app bT).toFunctor.Full :=
    ⟨fun {x y} ψ =>
      ⟨⟨ψ.fst, discreteCat_hom_of_eq (by
          have h1 := Discrete.eq_of_hom ψ.snd
          change x.snd.down.as ≫ iW = y.snd.down.as ≫ iW at h1
          exact (cancel_mono iW).mp h1), Discrete.hom_eq⟩,
        Limits.CategoricalPullback.hom_ext rfl (Discrete.hom_eq)⟩⟩
  have hmapW_faith : (mapW.app bT).toFunctor.Faithful :=
    ⟨fun {x y} φ₁ φ₂ h =>
      Limits.CategoricalPullback.hom_ext
        (congrArg (fun m : (mapW.app bT).toFunctor.obj x ⟶ (mapW.app bT).toFunctor.obj y => m.fst) h)
        (Discrete.hom_eq)⟩
  have hEL_full : (EL.inv.app bT).toFunctor.Full := @Functor.IsEquivalence.full _ _ _ _ _ hELinv
  have hEL_faith : (EL.inv.app bT).toFunctor.Faithful := @Functor.IsEquivalence.faithful _ _ _ _ _ hELinv
  have hFaith : (e_left.app bT).toFunctor.Faithful :=
    ⟨fun {x y} φ₁ φ₂ h =>
      hmapW_faith.map_injective (hEL_faith.map_injective (congrArg (fun m => m.hom) h))⟩
  have hFull : (e_left.app bT).toFunctor.Full :=
    ⟨fun {x y} ψ => by
      obtain ⟨ψ₁, hψ₁⟩ := hEL_full.map_surjective ψ.hom
      obtain ⟨ψ₀, hψ₀⟩ := hmapW_full.map_surjective ψ₁
      exact ⟨ψ₀, InducedCategory.hom_ext
        ((congrArg (EL.inv.app bT).toFunctor.map hψ₀).trans hψ₁)⟩⟩
  rw [@Functor.isEquivalence_iff_essImage_of_full_of_faithful _ _ _ _ _ hFull hFaith]
  apply le_antisymm le_top
  rintro ⟨v, hv⟩ _
  obtain ⟨u, hu⟩ := (hP_iff T v).mp hv
  let Lv := (L.app bT).toFunctor.obj v
  let x : (StackOver.twoFibreProduct ψ_Ba hW_to_Ba).X.toSchPseudofunctor.obj bT :=
    { fst := Lv.fst
      snd := ⟨⟨u⟩⟩
      iso := Lv.iso ≪≫ discreteCat_iso_of_eq (by
        change Lv.snd.down.as ≫ π_Eab = u ≫ (iW ≫ π_Eab)
        rw [← Category.assoc, hu]; rfl) }
  let isoMap : (mapW.app bT).toFunctor.obj x ≅ Lv :=
    Limits.CategoricalPullback.mkIso (Iso.refl Lv.fst) (discreteCat_iso_of_eq hu)
      (Discrete.hom_eq)
  let isoV : (toV_W.app bT).toFunctor.obj x ≅ v :=
    (EL.inv.app bT).toFunctor.mapIso isoMap ≪≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp EL.unit bT)).app v).symm
  exact ⟨x, ⟨(P.prop bT).isoMk isoV⟩⟩

/-- If `V_E ≃ Y ×_{hB B_a} schemeStack E_{a,b}` via `(π_E, φ)` and `Z_E = Z_sch.inverseImage φ`,
then the open complement `(Z_E.openComplement V_E).1` is fibrewise equivalent to
`Y ×_{hB B_a} schemeStack Ω_{a,b}` compatibly with the projection to `Y`, and the closed substack
`Z_E.toStackOver V_E` is fibrewise equivalent to `Y ×_{hB B_a} schemeStack Z_{a,b}`. -/
theorem openAndClosed_equiv_twoFibreProduct
    {S : Scheme.{u}} {Y V_E : StackOver S} {B_a : Over S}
    (π_E : StackOver.Hom V_E Y)
    (ψ_Ba : StackOver.Hom Y (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))))
    {E_ab Ω_ab Z_ab : Scheme.{u}}
    (π_Eab : E_ab ⟶ B_a.left)
    (ι_Ω : Ω_ab ⟶ E_ab) [IsOpenImmersion ι_Ω]
    (ι_Z : Z_ab ⟶ E_ab) [AlgebraicGeometry.IsClosedImmersion ι_Z]
    (Z_sch : ClosedSubstack (schemeStack E_ab))
    (hZ_iff : ∀ (T : Scheme.{u}) (g : T ⟶ E_ab),
      Z_sch.objects.prop ⟨op T⟩ ⟨⟨g⟩⟩ ↔ ∃ u : T ⟶ Z_ab, u ≫ ι_Z = g)
    (hΩ_iff : ∀ (T : Scheme.{u}) (g : T ⟶ E_ab),
      (Z_sch.openComplementObjects (schemeStack E_ab)).prop ⟨op T⟩ ⟨⟨g⟩⟩ ↔
        ∃ u : T ⟶ Ω_ab, u ≫ ι_Ω = g)
    (φ : StackInGroupoids.Hom V_E.X (schemeStack E_ab))
    (θ : @Iso (V_E.X.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))).X.toSchPseudofunctor) _
      (π_E.left.vcomp ψ_Ba.left) (φ.vcomp (schemeStackMap π_Eab)))
    (hCart : ∀ T : Scheme.{u},
      ((twoFibreProductLift.{u, u + 1} ψ_Ba.left (schemeStackMap π_Eab) π_E.left φ θ).app
        ⟨op T⟩).toFunctor.IsEquivalence) :
    let Z_E := Z_sch.inverseImage φ
    let hΩ_to_Ba : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map ((ι_Ω ≫ π_Eab) ≫ B_a.hom))))
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))) :=
      StackOver.Hom.mk' (schemeStackMap (ι_Ω ≫ π_Eab)) (fun T x => by
        change (pt (yoneda.obj Ω_ab) x ≫ (ι_Ω ≫ π_Eab)) ≫ B_a.hom =
          pt (yoneda.obj Ω_ab) x ≫ ((ι_Ω ≫ π_Eab) ≫ B_a.hom)
        rw [Category.assoc])
    let hZ_to_Ba : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map ((ι_Z ≫ π_Eab) ≫ B_a.hom))))
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))) :=
      StackOver.Hom.mk' (schemeStackMap (ι_Z ≫ π_Eab)) (fun T x => by
        change (pt (yoneda.obj Z_ab) x ≫ (ι_Z ≫ π_Eab)) ≫ B_a.hom =
          pt (yoneda.obj Z_ab) x ≫ ((ι_Z ≫ π_Eab) ≫ B_a.hom)
        rw [Category.assoc])
    (∃ e_open : StackOver.Hom (StackOver.twoFibreProduct ψ_Ba hΩ_to_Ba) (Z_E.openComplement V_E).1,
      e_open.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct ψ_Ba hΩ_to_Ba).X.toSchPseudofunctor)
        (G := Y.X.toSchPseudofunctor))
        (e_open.left.vcomp ((Z_E.openComplement V_E).2.left.vcomp π_E.left))
        (StackOver.twoFibreProductFst ψ_Ba hΩ_to_Ba).left)) ∧
    (∃ e_closed : StackOver.Hom (StackOver.twoFibreProduct ψ_Ba hZ_to_Ba) (Z_E.toStackOver V_E),
      e_closed.left.IsFiberwiseEquiv) := by
  intro Z_E hΩ_to_Ba hZ_to_Ba
  have hZE_spec : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : V_E.X.toSchPseudofunctor.obj T),
      Z_E.objects.prop T v ↔ Z_sch.objects.prop T ((φ.app T).toFunctor.obj v) :=
    (Z_sch.existsUnique_inverseImage φ).exists.choose_spec
  have hZE_open_iff : ∀ (T : Scheme.{u}) (v : V_E.X.toSchPseudofunctor.obj ⟨op T⟩),
      (Z_E.openComplementObjects V_E.X).prop ⟨op T⟩ v ↔
        ∃ u : T ⟶ Ω_ab, u ≫ ι_Ω = ((φ.app ⟨op T⟩).toFunctor.obj v).down.as := by
    intro T v
    rw [← hΩ_iff T ((φ.app ⟨op T⟩).toFunctor.obj v).down.as]
    constructor
    · intro hv K _ p hZ
      apply hv K p
      rw [hZE_spec]
      have : (Z_sch.objects.prop ⟨op (Spec (.of K))⟩).IsClosedUnderIsomorphisms :=
        Z_sch.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
      exact (Z_sch.objects.prop _).prop_of_iso
        ((Cat.Hom.toNatIso (φ.naturality p.op.toLoc)).symm.app v) hZ
    · intro hφ K _ p hZ
      rw [hZE_spec] at hZ
      apply hφ K p
      have : (Z_sch.objects.prop ⟨op (Spec (.of K))⟩).IsClosedUnderIsomorphisms :=
        Z_sch.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
      exact (Z_sch.objects.prop _).prop_of_iso
        ((Cat.Hom.toNatIso (φ.naturality p.op.toLoc)).app v) hZ
  have hZE_closed_iff : ∀ (T : Scheme.{u}) (v : V_E.X.toSchPseudofunctor.obj ⟨op T⟩),
      Z_E.objects.prop ⟨op T⟩ v ↔
        ∃ u : T ⟶ Z_ab, u ≫ ι_Z = ((φ.app ⟨op T⟩).toFunctor.obj v).down.as :=
    fun T v => (hZE_spec ⟨op T⟩ v).trans (hZ_iff T ((φ.app ⟨op T⟩).toFunctor.obj v).down.as)
  obtain ⟨e_open_left, he_open_eq, ⟨hcell_open⟩⟩ :=
    subscheme_pullback_equiv_fullsubcategory π_E ψ_Ba π_Eab ι_Ω φ θ hCart
      (Z_E.openComplementObjects V_E.X) hZE_open_iff
  let _ : Z_E.objects.IsClosedUnderMapObj := Z_E.isClosedUnderMapObj
  obtain ⟨e_closed_left, he_closed_eq, ⟨hcell_closed⟩⟩ :=
    subscheme_pullback_equiv_fullsubcategory π_E ψ_Ba π_Eab ι_Z φ θ hCart
      Z_E.objects hZE_closed_iff
  let e_open : StackOver.Hom (StackOver.twoFibreProduct ψ_Ba hΩ_to_Ba) (Z_E.openComplement V_E).1 :=
    StackOver.Hom.mk' e_open_left (fun T x =>
      (π_E.str_app T (((Z_E.openComplement V_E).2.left.app ⟨op T⟩).toFunctor.obj
        ((e_open_left.app ⟨op T⟩).toFunctor.obj x))).symm.trans
        ((hom_eq (yoneda.obj S) ((Y.toBase.app ⟨op T⟩).toFunctor.map
          ((hcell_open.hom.as.app ⟨op T⟩).toNatTrans.app x))).trans
            ((StackOver.twoFibreProductFst ψ_Ba hΩ_to_Ba).str_app T x)))
  let e_closed : StackOver.Hom (StackOver.twoFibreProduct ψ_Ba hZ_to_Ba) (Z_E.toStackOver V_E) :=
    StackOver.Hom.mk' e_closed_left (fun T x =>
      (π_E.str_app T (((Z_E.objects.ι).app ⟨op T⟩).toFunctor.obj
        ((e_closed_left.app ⟨op T⟩).toFunctor.obj x))).symm.trans
        ((hom_eq (yoneda.obj S) ((Y.toBase.app ⟨op T⟩).toFunctor.map
          ((hcell_closed.hom.as.app ⟨op T⟩).toNatTrans.app x))).trans
            ((StackOver.twoFibreProductFst ψ_Ba hZ_to_Ba).str_app T x)))
  exact ⟨⟨e_open, (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr he_open_eq, ⟨hcell_open⟩⟩,
    ⟨e_closed, (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr he_closed_eq⟩⟩

end OpenComplementPullbackEquiv


end HodgeAtoms.Stack
