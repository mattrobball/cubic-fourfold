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
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_pullback
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section EdidinGrahamBundleAssembly

/-- Replacing the second leg of a `CategoricalPullback` by an equivalent functor induces an
equivalence on categorical pullbacks. -/
lemma catPullback_mapSnd_isEquiv
    {C D₁ D₂ E : Type*} [Category C] [Category D₁] [Category D₂] [Category E]
    (f : C ⥤ E) (g₁ : D₁ ⥤ E) (g₂ : D₂ ⥤ E)
    (K : D₁ ⥤ D₂) [K.IsEquivalence] (α : g₁ ≅ K ⋙ g₂) :
    let F : Limits.CategoricalPullback f g₁ ⥤ Limits.CategoricalPullback f g₂ :=
      { obj := fun x => ⟨x.fst, K.obj x.snd, x.iso ≪≫ α.app x.snd⟩
        map := fun {x y} φ => ⟨φ.fst, K.map φ.snd, by
          change f.map φ.fst ≫ (y.iso.hom ≫ α.hom.app y.snd) =
            (x.iso.hom ≫ α.hom.app x.snd) ≫ g₂.map (K.map φ.snd)
          rw [← Category.assoc, φ.w, Category.assoc, Category.assoc, α.hom.naturality φ.snd]; rfl⟩
        map_id := fun x => Limits.CategoricalPullback.hom_ext rfl (K.map_id x.snd)
        map_comp := fun φ ψ => Limits.CategoricalPullback.hom_ext rfl (K.map_comp φ.snd ψ.snd) }
    F.IsEquivalence := by
  intro F
  let eK := K.asEquivalence
  let G : Limits.CategoricalPullback f g₂ ⥤ Limits.CategoricalPullback f g₁ :=
    { obj := fun y =>
        ⟨y.fst, eK.inverse.obj y.snd,
         y.iso ≪≫ (g₂.mapIso (eK.counitIso.app y.snd)).symm ≪≫ α.symm.app (eK.inverse.obj y.snd)⟩
      map := fun {y₁ y₂} ψ =>
        ⟨ψ.fst, eK.inverse.map ψ.snd, by
          change f.map ψ.fst ≫ (y₂.iso.hom ≫ g₂.map (eK.counitIso.inv.app y₂.snd) ≫
              α.inv.app (eK.inverse.obj y₂.snd)) =
            (y₁.iso.hom ≫ g₂.map (eK.counitIso.inv.app y₁.snd) ≫
              α.inv.app (eK.inverse.obj y₁.snd)) ≫ g₁.map (eK.inverse.map ψ.snd)
          rw [← Category.assoc, ψ.w, Category.assoc, Category.assoc, Category.assoc,
            ← α.inv.naturality (eK.inverse.map ψ.snd)]
          simp only [Functor.comp_map]
          have hstep : g₂.map ψ.snd ≫ g₂.map (eK.counitIso.inv.app y₂.snd) =
              g₂.map (eK.counitIso.inv.app y₁.snd) ≫ g₂.map (K.map (eK.inverse.map ψ.snd)) := by
            rw [← g₂.map_comp, ← g₂.map_comp]
            exact congrArg g₂.map (eK.counitIso.inv.naturality ψ.snd)
          rw [← Category.assoc (g₂.map ψ.snd), hstep, Category.assoc]⟩
      map_id := fun y => Limits.CategoricalPullback.hom_ext rfl (eK.inverse.map_id y.snd)
      map_comp := fun ψ₁ ψ₂ =>
        Limits.CategoricalPullback.hom_ext rfl (eK.inverse.map_comp ψ₁.snd ψ₂.snd) }
  let unitIso : 𝟭 (Limits.CategoricalPullback f g₁) ≅ F ⋙ G :=
    NatIso.ofComponents
      (fun x =>
        Limits.CategoricalPullback.mkIso (Iso.refl x.fst) (eK.unitIso.app x.snd) (by
          dsimp only [F, G, Functor.comp_obj, Functor.id_obj, Iso.trans_hom, Iso.symm_hom,
            Functor.mapIso_hom, Functor.mapIso_inv, Iso.refl_hom]
          rw [f.map_id, Category.id_comp, Category.assoc]
          have htri : eK.counitIso.inv.app (K.obj x.snd) = K.map (eK.unitIso.hom.app x.snd) := by
            rw [← Category.id_comp (eK.counitIso.inv.app _)]
            erw [← eK.functor_unitIso_comp x.snd]
            rw [Category.assoc]
            erw [Iso.hom_inv_id_app, Category.comp_id]
            rfl
          change x.iso.hom ≫ α.hom.app x.snd ≫ g₂.map (eK.counitIso.inv.app (K.obj x.snd)) ≫
              α.inv.app (eK.inverse.obj (K.obj x.snd)) =
            x.iso.hom ≫ g₁.map (eK.unitIso.hom.app x.snd)
          rw [htri, ← Category.assoc (α.hom.app x.snd)]
          erw [← α.hom.naturality (eK.unitIso.hom.app x.snd)]
          rw [Category.assoc]
          erw [Iso.hom_inv_id_app, Category.comp_id]))
      (fun {x₁ x₂} φ =>
        Limits.CategoricalPullback.hom_ext
          ((Category.comp_id φ.fst).trans (Category.id_comp φ.fst).symm)
          (eK.unitIso.hom.naturality φ.snd))
  let counitIso : G ⋙ F ≅ 𝟭 (Limits.CategoricalPullback f g₂) :=
    NatIso.ofComponents
      (fun y =>
        Limits.CategoricalPullback.mkIso (Iso.refl y.fst) (eK.counitIso.app y.snd) (by
          dsimp only [F, G, Functor.comp_obj, Functor.id_obj, Iso.trans_hom, Iso.symm_hom,
            Functor.mapIso_hom, Functor.mapIso_inv, Iso.refl_hom]
          change f.map (𝟙 y.fst) ≫ y.iso.hom =
            ((y.iso.hom ≫ g₂.map (eK.counitIso.inv.app y.snd) ≫
              α.inv.app (eK.inverse.obj y.snd)) ≫ α.hom.app (eK.inverse.obj y.snd)) ≫
              g₂.map (eK.counitIso.hom.app y.snd)
          rw [f.map_id, Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
            ← Category.assoc (α.inv.app _), Iso.inv_hom_id_app, Category.id_comp,
            ← g₂.map_comp, Iso.inv_hom_id_app]
          erw [g₂.map_id, Category.comp_id]))
      (fun {y₁ y₂} ψ =>
        Limits.CategoricalPullback.hom_ext
          ((Category.comp_id ψ.fst).trans (Category.id_comp ψ.fst).symm)
          (eK.counitIso.hom.naturality ψ.snd))
  exact (CategoryTheory.Equivalence.mk F G unitIso counitIso).isEquivalence_functor

/-- Base change of a fibrewise equivalence on the second leg: `π₁ : CategoricalPullback f g ⥤ C`
is an equivalence when `g` is an equivalence. -/
lemma catPullback_fst_isEquiv {C D E : Type*} [Category C] [Category D] [Category E]
    (f : C ⥤ E) (g : D ⥤ E) [g.IsEquivalence] :
    (Limits.CategoricalPullback.π₁ f g).IsEquivalence := by
  let fstF : Limits.CategoricalPullback f g ⥤ C := Limits.CategoricalPullback.π₁ f g
  let invF : C ⥤ Limits.CategoricalPullback f g :=
    { obj := fun x =>
        ⟨x, g.objPreimage (f.obj x), (g.objObjPreimageIso (f.obj x)).symm⟩
      map := fun {x₁ x₂} h =>
        ⟨h, g.preimage ((g.objObjPreimageIso (f.obj x₁)).hom ≫ f.map h ≫
            (g.objObjPreimageIso (f.obj x₂)).inv), by simp⟩
      map_id := fun x => by
        refine Limits.CategoricalPullback.hom_ext rfl ?_
        apply g.map_injective; simp
      map_comp := fun h₁ h₂ => by
        refine Limits.CategoricalPullback.hom_ext rfl ?_
        apply g.map_injective; simp [Category.assoc] }
  let unitIso : 𝟭 (Limits.CategoricalPullback f g) ≅ fstF ⋙ invF :=
    NatIso.ofComponents
      (fun z =>
        { hom :=
            ⟨𝟙 z.fst, g.preimage (z.iso.inv ≫ (g.objObjPreimageIso (f.obj z.fst)).inv), by
               dsimp only [fstF, invF, Functor.comp_obj, Functor.id_obj, Limits.CategoricalPullback.π₁,
                 Iso.symm_hom]
               rw [Functor.map_preimage, f.map_id, Category.id_comp, ← Category.assoc,
                 Iso.hom_inv_id, Category.id_comp]⟩
          inv :=
            ⟨𝟙 z.fst, g.preimage ((g.objObjPreimageIso (f.obj z.fst)).hom ≫ z.iso.hom), by
               dsimp only [fstF, invF, Functor.comp_obj, Functor.id_obj, Limits.CategoricalPullback.π₁,
                 Iso.symm_hom]
               rw [Functor.map_preimage, f.map_id, Category.id_comp, ← Category.assoc,
                 Iso.inv_hom_id, Category.id_comp]⟩
          hom_inv_id := by
            refine Limits.CategoricalPullback.hom_ext (Category.comp_id (𝟙 z.fst)) ?_
            apply g.map_injective
            show g.map (g.preimage (z.iso.inv ≫ (g.objObjPreimageIso (f.obj z.fst)).inv) ≫
                g.preimage ((g.objObjPreimageIso (f.obj z.fst)).hom ≫ z.iso.hom)) = g.map (𝟙 z.snd)
            simp only [g.map_comp, g.map_id, Functor.map_preimage, Category.assoc,
              Iso.inv_hom_id_assoc, Iso.inv_hom_id]
          inv_hom_id := by
            refine Limits.CategoricalPullback.hom_ext (Category.comp_id (𝟙 z.fst)) ?_
            apply g.map_injective
            show g.map (g.preimage ((g.objObjPreimageIso (f.obj z.fst)).hom ≫ z.iso.hom) ≫
                g.preimage (z.iso.inv ≫ (g.objObjPreimageIso (f.obj z.fst)).inv)) =
              g.map (𝟙 (g.objPreimage (f.obj z.fst)))
            simp only [g.map_comp, g.map_id, Functor.map_preimage, Category.assoc,
              Iso.hom_inv_id_assoc, Iso.hom_inv_id] })
      (fun {z₁ z₂} φ => by
        refine Limits.CategoricalPullback.hom_ext
          ((Category.comp_id φ.fst).trans (Category.id_comp φ.fst).symm) ?_
        apply g.map_injective
        show g.map (φ.snd ≫ g.preimage (z₂.iso.inv ≫ (g.objObjPreimageIso (f.obj z₂.fst)).inv)) =
          g.map (g.preimage (z₁.iso.inv ≫ (g.objObjPreimageIso (f.obj z₁.fst)).inv) ≫
            g.preimage ((g.objObjPreimageIso (f.obj z₁.fst)).hom ≫ f.map φ.fst ≫
              (g.objObjPreimageIso (f.obj z₂.fst)).inv))
        simp only [g.map_comp, Functor.map_preimage, Category.assoc, Iso.inv_hom_id_assoc]
        have hφ : z₁.iso.inv ≫ f.map φ.fst = g.map φ.snd ≫ z₂.iso.inv := by
          rw [Iso.inv_comp_eq, ← Category.assoc, ← φ.w, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (g.objObjPreimageIso (f.obj z₂.fst)).inv) hφ.symm).trans
            (Category.assoc _ _ _)))
  let counitIso : invF ⋙ fstF ≅ 𝟭 C := Iso.refl _
  exact (CategoryTheory.Equivalence.mk fstF invF unitIso counitIso).isEquivalence_functor

/-- Pasting of categorical pullbacks: `A ×_B (B ×_C D) ≃ A ×_C D`. -/
def catPullback_paste_equiv
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (u : A ⥤ B) (v : B ⥤ C) (w : D ⥤ C) :
    Limits.CategoricalPullback u (Limits.CategoricalPullback.π₁ v w) ≌
      Limits.CategoricalPullback (u ⋙ v) w :=
  let β := (CatCommSq.iso (Limits.CategoricalPullback.π₁ v w)
    (Limits.CategoricalPullback.π₂ v w) v w).symm
  have : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (Limits.CategoricalPullback.π₂ v w) (Limits.CategoricalPullback.π₁ v w) w v β).IsEquivalence :=
    { faithful := ⟨fun h => Limits.CategoricalPullback.hom_ext
        (congrArg Limits.CategoricalPullback.Hom.snd h)
        (congrArg Limits.CategoricalPullback.Hom.fst h)⟩
      full := ⟨fun {x y} g => ⟨⟨g.snd, g.fst, by
        have h := g.w
        simp [β] at h
        exact ((Iso.eq_inv_comp x.iso).1
          (((Iso.comp_inv_eq y.iso).1 h).trans (Category.assoc _ _ _))).symm⟩, Limits.CategoricalPullback.hom_ext rfl rfl⟩⟩
      essSurj := ⟨fun y => ⟨⟨y.snd, y.fst, y.iso.symm⟩,
        ⟨Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          simp [β]
          erw [w.map_id, v.map_id, Category.id_comp, Category.comp_id])⟩⟩⟩ }
  (Limits.CategoricalPullback.swapEquiv u (Limits.CategoricalPullback.π₁ v w)).trans
    ((Stacks.CategoryTheory.Limits.CategoricalPullback.pasteCancel
      (Limits.CategoricalPullback.π₁ v w) u (Limits.CategoricalPullback.π₂ v w) w v
      β).asEquivalence.trans (Limits.CategoricalPullback.swapEquiv w (u ⋙ v)))

/-- Cancelling a postcomposed equivalence on the target of a `CategoricalPullback`. -/
def catPullback_cancel_equiv
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (f : A ⥤ C) (g : B ⥤ C) (K : C ⥤ D) [K.IsEquivalence] :
    Limits.CategoricalPullback (f ⋙ K) (g ⋙ K) ≌ Limits.CategoricalPullback f g :=
  let eK := K.asEquivalence
  let ffK := eK.fullyFaithfulFunctor
  let cancelK : Limits.CategoricalPullback (f ⋙ K) (g ⋙ K) ⥤ Limits.CategoricalPullback f g :=
    { obj := fun z => ⟨z.fst, z.snd, ffK.preimageIso z.iso⟩
      map := fun {x y} m => ⟨m.fst, m.snd, by
        apply ffK.map_injective
        change K.map (f.map m.fst ≫ (ffK.preimageIso y.iso).hom) =
          K.map ((ffK.preimageIso x.iso).hom ≫ g.map m.snd)
        rw [K.map_comp, K.map_comp]
        exact (congrArg (K.map (f.map m.fst) ≫ ·) (ffK.map_preimage y.iso.hom)).trans
          (m.w.trans (congrArg (· ≫ K.map (g.map m.snd)) (ffK.map_preimage x.iso.hom).symm))⟩
      map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
      map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
  let addK : Limits.CategoricalPullback f g ⥤ Limits.CategoricalPullback (f ⋙ K) (g ⋙ K) :=
    { obj := fun z => ⟨z.fst, z.snd, K.mapIso z.iso⟩
      map := fun m => ⟨m.fst, m.snd,
        (K.map_comp _ _).symm.trans ((congrArg K.map m.w).trans (K.map_comp _ _))⟩
      map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
      map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
  CategoryTheory.Equivalence.mk cancelK addK
    (NatIso.ofComponents (fun z => Limits.CategoricalPullback.mkIso (Iso.refl z.fst) (Iso.refl z.snd) (by
      have hL : (f ⋙ K).map (𝟙 z.fst) ≫ (K.mapIso (ffK.preimageIso z.iso)).hom = z.iso.hom :=
        (congrArg (· ≫ _) ((f ⋙ K).map_id z.fst)).trans
          ((Category.id_comp _).trans (ffK.map_preimage z.iso.hom))
      have hR : z.iso.hom ≫ (g ⋙ K).map (𝟙 z.snd) = z.iso.hom :=
        (congrArg (z.iso.hom ≫ ·) ((g ⋙ K).map_id z.snd)).trans (Category.comp_id _)
      exact hL.trans hR.symm)) (fun _ => Limits.CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (NatIso.ofComponents (fun z => Limits.CategoricalPullback.mkIso (Iso.refl z.fst) (Iso.refl z.snd) (by
      apply ffK.map_injective
      have hL : K.map (f.map (𝟙 z.fst) ≫ z.iso.hom) = K.map z.iso.hom :=
        congrArg K.map ((congrArg (· ≫ z.iso.hom) (f.map_id z.fst)).trans (Category.id_comp _))
      have hR : K.map ((ffK.preimageIso (K.mapIso z.iso)).hom ≫ g.map (𝟙 z.snd)) = K.map z.iso.hom :=
        (congrArg K.map ((congrArg (_ ≫ ·) (g.map_id z.snd)).trans (Category.comp_id _))).trans
          (ffK.map_preimage (K.mapIso z.iso).hom)
      exact hL.trans hR.symm)) (fun _ => Limits.CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- Replacing the first leg of a `CategoricalPullback` by a naturally isomorphic functor
induces an equivalence on categorical pullbacks. -/
lemma catPullback_isoFst_isEquiv
    {C D E : Type*} [Category C] [Category D] [Category E]
    (f₁ f₂ : C ⥤ E) (g : D ⥤ E) (α : f₂ ≅ f₁) :
    let F : Limits.CategoricalPullback f₁ g ⥤ Limits.CategoricalPullback f₂ g :=
      { obj := fun z => ⟨z.fst, z.snd, α.app z.fst ≪≫ z.iso⟩
        map := fun {x y} m => ⟨m.fst, m.snd,
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ y.iso.hom) (α.hom.naturality m.fst)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg ((α.app x.fst).hom ≫ ·) m.w).trans (Category.assoc _ _ _).symm)))⟩
        map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
        map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
    F.IsEquivalence := by
  intro F
  let G : Limits.CategoricalPullback f₂ g ⥤ Limits.CategoricalPullback f₁ g :=
    { obj := fun z => ⟨z.fst, z.snd, α.symm.app z.fst ≪≫ z.iso⟩
      map := fun {x y} m => ⟨m.fst, m.snd,
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ y.iso.hom) (α.inv.naturality m.fst)).trans
            ((Category.assoc _ _ _).trans
              ((congrArg ((α.symm.app x.fst).hom ≫ ·) m.w).trans (Category.assoc _ _ _).symm)))⟩
      map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
      map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
  refine (CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents (fun z => Limits.CategoricalPullback.mkIso (Iso.refl z.fst) (Iso.refl z.snd) (by
      have h1 : f₁.map (𝟙 z.fst) ≫ ((α.symm.app z.fst).hom ≫ (α.app z.fst).hom ≫ z.iso.hom) = z.iso.hom := by
        rw [f₁.map_id, Category.id_comp, ← Category.assoc, Iso.app_hom, Iso.app_hom]
        change (α.inv.app z.fst ≫ α.hom.app z.fst) ≫ z.iso.hom = z.iso.hom
        rw [Iso.inv_hom_id_app, Category.id_comp]
      exact h1.trans ((Category.comp_id _).symm.trans (congrArg (z.iso.hom ≫ ·) (g.map_id z.snd).symm))))
      (fun _ => Limits.CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (NatIso.ofComponents (fun z => Limits.CategoricalPullback.mkIso (Iso.refl z.fst) (Iso.refl z.snd) (by
      have h1 : f₂.map (𝟙 z.fst) ≫ z.iso.hom = z.iso.hom := by rw [f₂.map_id, Category.id_comp]
      have h2 : ((α.app z.fst).hom ≫ (α.symm.app z.fst).hom ≫ z.iso.hom) ≫ g.map (𝟙 z.snd) = z.iso.hom := by
        rw [g.map_id, Category.comp_id, ← Category.assoc, Iso.app_hom, Iso.app_hom]
        change (α.hom.app z.fst ≫ α.inv.app z.fst) ≫ z.iso.hom = z.iso.hom
        rw [Iso.hom_inv_id_app, Category.id_comp]
      exact h1.trans h2.symm))
      (fun _ => Limits.CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))).isEquivalence_functor

/-- Transfer the 2-cartesian property of `V_E ≃ Y ×_{M_0} V_0` across the equivalences
`t_V0 : E_ab ≃ V_0` and `s_0 : B_a ≃ M_0` to obtain `V_E ≃ Y ×_{B_a} E_ab`. -/
lemma eg_bundle_cartesian_Eab
    {Y V_E V_0 M_0 : SchPseudofunctor.{u}} {B_a E_ab : Scheme.{u}}
    (π_E : V_E ⟶ Y) (ψ_Ba : Y ⟶ (schemeStack B_a).toSchPseudofunctor)
    (p_0 : V_0 ⟶ M_0)
    (E_snd0 : Bicategory.Equivalence M_0 (schemeStack B_a).toSchPseudofunctor)
    (π_Eab : E_ab ⟶ B_a)
    (t_V0 : (schemeStack E_ab).toSchPseudofunctor ⟶ V_0)
    (E_tV0 : Bicategory.Equivalence (schemeStack E_ab).toSchPseudofunctor V_0)
    (hE_tV0_hom : E_tV0.hom = t_V0)
    (ht_V0_p0 : t_V0 ≫ p_0 ≅ schemeStackMap π_Eab ≫ E_snd0.inv)
    (φ_V0 : V_E ⟶ V_0)
    (θ_V0 : φ_V0 ≫ p_0 ≅ π_E ≫ (ψ_Ba ≫ E_snd0.inv))
    (hCart_V0 : ∀ T : Scheme.{u},
      ((twoFibreProductLift.{u, u + 1} p_0 (ψ_Ba ≫ E_snd0.inv) φ_V0 π_E θ_V0).app
        ⟨op T⟩).toFunctor.IsEquivalence)
    (θ_Eab : π_E ≫ ψ_Ba ≅ (φ_V0 ≫ E_tV0.inv) ≫ schemeStackMap π_Eab) :
    ∀ T : Scheme.{u},
      ((twoFibreProductLift.{u, u + 1} ψ_Ba (schemeStackMap π_Eab) π_E (φ_V0 ≫ E_tV0.inv) θ_Eab).app
        ⟨op T⟩).toFunctor.IsEquivalence := by
  subst hE_tV0_hom
  let s_0 := E_snd0.inv
  let ψ_M0 := ψ_Ba ≫ s_0
  let φ_Eab := φ_V0 ≫ E_tV0.inv
  intro T
  let bT : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op T⟩
  have hV0T := hCart_V0 T
  let flipF : Limits.CategoricalPullback (p_0.app bT).toFunctor (ψ_M0.app bT).toFunctor ⥤
      Limits.CategoricalPullback (ψ_M0.app bT).toFunctor (p_0.app bT).toFunctor :=
    { obj := fun z => ⟨z.snd, z.fst, z.iso.symm⟩
      map := fun m => ⟨m.snd, m.fst, by
        dsimp only [Iso.symm_hom]
        rw [Iso.comp_inv_eq, Category.assoc, m.w, Iso.inv_hom_id_assoc]⟩
      map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
      map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
  have hflip_equiv : flipF.IsEquivalence := by
    let flipInv : Limits.CategoricalPullback (ψ_M0.app bT).toFunctor (p_0.app bT).toFunctor ⥤
        Limits.CategoricalPullback (p_0.app bT).toFunctor (ψ_M0.app bT).toFunctor :=
      { obj := fun z => ⟨z.snd, z.fst, z.iso.symm⟩
        map := fun m => ⟨m.snd, m.fst, by
          dsimp only [Iso.symm_hom]
          rw [Iso.comp_inv_eq, Category.assoc, m.w, Iso.inv_hom_id_assoc]⟩
        map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
        map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
    exact (CategoryTheory.Equivalence.mk flipF flipInv (Iso.refl _) (Iso.refl _)).isEquivalence_functor
  let α_p0 : (p_0.app bT).toFunctor ≅
      (E_tV0.inv.app bT).toFunctor ⋙ ((schemeStackMap π_Eab).app bT).toFunctor ⋙
        (s_0.app bT).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      ((Bicategory.leftUnitor p_0).symm ≪≫ Bicategory.whiskerRightIso E_tV0.counit.symm p_0 ≪≫
        (α_ E_tV0.inv E_tV0.hom p_0) ≪≫ Bicategory.whiskerLeftIso E_tV0.inv ht_V0_p0 ≪≫
        (α_ E_tV0.inv (schemeStackMap π_Eab) s_0).symm) bT)
  have hSnd_inv : (E_tV0.inv.app bT).toFunctor.IsEquivalence :=
    strongTrans_equiv_inv_isEquiv E_tV0 bT
  let mapSnd : Limits.CategoricalPullback (ψ_M0.app bT).toFunctor (p_0.app bT).toFunctor ⥤
      Limits.CategoricalPullback (ψ_M0.app bT).toFunctor
        (((schemeStackMap π_Eab).app bT).toFunctor ⋙ (s_0.app bT).toFunctor) :=
    { obj := fun z => ⟨z.fst, (E_tV0.inv.app bT).toFunctor.obj z.snd, z.iso ≪≫ α_p0.app z.snd⟩
      map := fun m => ⟨m.fst, (E_tV0.inv.app bT).toFunctor.map m.snd, by
        dsimp only [Iso.trans_hom]
        rw [← Category.assoc, m.w, Category.assoc, Category.assoc, Iso.app_hom, Iso.app_hom,
          α_p0.hom.naturality m.snd]; rfl⟩
      map_id := fun z => Limits.CategoricalPullback.hom_ext rfl
        ((E_tV0.inv.app bT).toFunctor.map_id z.snd)
      map_comp := fun m₁ m₂ => Limits.CategoricalPullback.hom_ext rfl
        ((E_tV0.inv.app bT).toFunctor.map_comp m₁.snd m₂.snd) }
  have hmapSnd_equiv : mapSnd.IsEquivalence :=
    @catPullback_mapSnd_isEquiv _ _ _ _ _ _ _ _ (ψ_M0.app bT).toFunctor (p_0.app bT).toFunctor
      (((schemeStackMap π_Eab).app bT).toFunctor ⋙ (s_0.app bT).toFunctor)
      (E_tV0.inv.app bT).toFunctor hSnd_inv α_p0
  have hs0_eq : (s_0.app bT).toFunctor.IsEquivalence :=
    strongTrans_equiv_inv_isEquiv E_snd0 bT
  let eCancel := @catPullback_cancel_equiv _ _ _ _ _ _ _ _
    (ψ_Ba.app bT).toFunctor ((schemeStackMap π_Eab).app bT).toFunctor (s_0.app bT).toFunctor hs0_eq
  let cancelS0 : Limits.CategoricalPullback (ψ_M0.app bT).toFunctor
        (((schemeStackMap π_Eab).app bT).toFunctor ⋙ (s_0.app bT).toFunctor) ⥤
      Limits.CategoricalPullback (ψ_Ba.app bT).toFunctor
        ((schemeStackMap π_Eab).app bT).toFunctor :=
    eCancel.functor
  have hcancel_equiv : cancelS0.IsEquivalence := eCancel.isEquivalence_functor
  have hTotal_equiv :
      (((twoFibreProductLift.{u, u + 1} p_0 ψ_M0 φ_V0 π_E θ_V0).app bT).toFunctor ⋙
        flipF ⋙ mapSnd ⋙ cancelS0).IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hV0T
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hflip_equiv
        (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hmapSnd_equiv hcancel_equiv))
  let natIso :
      ((twoFibreProductLift.{u, u + 1} p_0 ψ_M0 φ_V0 π_E θ_V0).app bT).toFunctor ⋙
        flipF ⋙ mapSnd ⋙ cancelS0 ≅
      ((twoFibreProductLift.{u, u + 1} ψ_Ba (schemeStackMap π_Eab) π_E φ_Eab θ_Eab).app bT).toFunctor :=
    NatIso.ofComponents
      (fun v => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)
        (Discrete.hom_eq))
      (fun _ => Limits.CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ natIso hTotal_equiv


end EdidinGrahamBundleAssembly

end HodgeAtoms.Stack
