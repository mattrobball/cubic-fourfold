module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_lift_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_c_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_c_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_c_branch
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_c_branch_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SpecialFibreDimension
import StacksFrontier.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.relative_diagonal_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cartesian_square_pullback_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_c_etale_two_fibre_iso_mk_cell
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The diagonal of a scheme chart `aV`: the lift of the identity along `aV`
twice is representable étale. Step of `canonicalChartRepEtaleAux`. -/
private theorem diagonalRepEtaleAux {𝒱 : StackInGroupoids.{u}} {U_V : Scheme.{u}}
    (aV : StackInGroupoids.Hom (schemeStack U_V) 𝒱)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} aV aV
        (HodgeAtoms.schemeStackMap (𝟙 U_V)) (HodgeAtoms.schemeStackMap (𝟙 U_V))
        (Iso.refl _)) := by
  -- The scheme-stack map of an identity is the identity strong transformation.
  have hid : (show (schemeStack U_V).toSchPseudofunctor ⟶
        (schemeStack U_V).toSchPseudofunctor
      from HodgeAtoms.schemeStackMap (𝟙 U_V)) ≅
      𝟙 (schemeStack U_V).toSchPseudofunctor :=
    eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom)
      (yoneda.map_id U_V)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapId (yoneda.obj U_V)
  -- The chosen relative diagonal and its projection isomorphisms, restated
  -- directly about `relativeStackDiagonal aV`.
  obtain ⟨eA, eB, hecompat⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{u, u + 1} aV aV
      (schemeStack U_V).toSchPseudofunctor).1 (𝟙 _) (𝟙 _) (Iso.refl _))
  simp only [Iso.refl_hom, Category.comp_id] at hecompat
  let eA' : relativeStackDiagonal.{u, u + 1} aV ≫
        TauCeti.Stack.twoFiberProduct.fst aV aV ≅
      𝟙 (schemeStack U_V).toSchPseudofunctor := eA
  let eB' : relativeStackDiagonal.{u, u + 1} aV ≫
        TauCeti.Stack.twoFiberProduct.snd aV aV ≅
      𝟙 (schemeStack U_V).toSchPseudofunctor := eB
  have hecompat' : eA'.hom ▷ aV =
      (α_ (relativeStackDiagonal.{u, u + 1} aV)
        (TauCeti.Stack.twoFiberProduct.fst aV aV) aV).hom ≫
        relativeStackDiagonal.{u, u + 1} aV ◁
          (TauCeti.Stack.twoFiberProduct.iso aV aV).hom ≫
        (α_ (relativeStackDiagonal.{u, u + 1} aV)
          (TauCeti.Stack.twoFiberProduct.snd aV aV) aV).inv ≫
        eB'.hom ▷ aV := hecompat
  have hδrep : IsRepresentableWith (HoldsViaSome @Etale)
      (relativeStackDiagonal.{u, u + 1} aV) :=
    isRepresentableEtale_relativeStackDiagonal haV
  refine isRepresentableWith_of_iso ?_ hδrep
  exact TauCeti.Stack.twoFiberProduct.isoMk aV aV
    (eA' ≪≫ hid.symm
      ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} aV aV _ _ _).symm)
    (eB' ≪≫ hid.symm
      ≪≫ (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} aV aV _ _ _).symm)
    (by
      have hδ : (α_ (relativeStackDiagonal.{u, u + 1} aV)
              (TauCeti.Stack.twoFiberProduct.fst aV aV) aV).hom ≫
            relativeStackDiagonal.{u, u + 1} aV ◁
              (TauCeti.Stack.twoFiberProduct.iso aV aV).hom ≫
            (α_ (relativeStackDiagonal.{u, u + 1} aV)
              (TauCeti.Stack.twoFiberProduct.snd aV aV) aV).inv ≫ eB'.hom ▷ aV
          = eA'.hom ▷ aV := hecompat'.symm
      rw [TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
        Bicategory.comp_whiskerRight,
        CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id,
        Iso.hom_inv_id, Iso.inv_hom_id, CategoryTheory.Category.assoc,
        Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
      rw [← hδ]
      simp only [← CategoryTheory.Category.assoc]
      rw [CategoryTheory.Category.assoc _
        ((TauCeti.Stack.twoFiberProduct.liftCompFst aV aV _ _ _).inv ▷ aV)
        ((TauCeti.Stack.twoFiberProduct.liftCompFst aV aV _ _ _).hom ▷ aV)]
      rw [← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight,
        CategoryTheory.Category.comp_id])

set_option backward.isDefEq.respectTransparency false in
/-- Abstract form of the whisker compatibility cell for the first
pasting comparison, over variable maps. Step of `pastingBetaRepEtaleAux`. -/
private theorem pastingPhiCellGeneral
    {X Y Y' W V U : SchPseudofunctor.{u}}
    {p : X ⟶ Y} {g : Y' ⟶ Y} {inclW : W ⟶ X} {inclV : V ⟶ Y}
    {q : W ⟶ V} {aW : U ⟶ W}
    (hqiso : q ≫ inclV ≅ inclW ≫ p)
    (eX' : (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g ((aW ≫ q) ≫ inclV)) ≫ (aW ≫ inclW)) ≫ p) ≅ ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g ((aW ≫ q) ≫ inclV)) ≫ g))
    (heX' : eX' = ((Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g ((aW ≫ q) ≫ inclV)) (aW ≫ inclW) p) ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g ((aW ≫ q) ≫ inclV)) (Pseudofunctor.StrongTrans.associator aW inclW p)) ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g ((aW ≫ q) ≫ inclV)) (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) aW hqiso.symm)) ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g ((aW ≫ q) ≫ inclV)) (Pseudofunctor.StrongTrans.associator aW q inclV).symm) ≪≫ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g ((aW ≫ q) ≫ inclV)).symm)) :
  let β1 := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p g
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g ((aW ≫ q) ≫ inclV)) ≫ (aW ≫ inclW)) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g ((aW ≫ q) ≫ inclV)) eX';
  let map1 := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW) β1 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g ((aW ≫ q) ≫ inclV))
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p g _ _ eX');
  let celln1 :=
    ((Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW)) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g) g) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW))
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p g).symm) ≪≫
      (Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW)) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) p).symm ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW)) p) ≪≫
      (Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW)) (aW ≫ inclW) p) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW))
        (Pseudofunctor.StrongTrans.associator aW inclW p)) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW))
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) aW hqiso.symm)) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW))
        (Pseudofunctor.StrongTrans.associator aW q inclV).symm));
  let n1 := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g ((aW ≫ q) ≫ inclV)
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW)) ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g)) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW)) celln1;
  let φ₁ :=
    ((Pseudofunctor.StrongTrans.associator map1 n1 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g ((aW ≫ q) ≫ inclV))) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) map1
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} g ((aW ≫ q) ≫ inclV) _ _ celln1)) ≪≫
      (Pseudofunctor.StrongTrans.associator map1 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW)) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g)).symm ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW) _ _
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p g _ _ eX')) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g)) ≪≫
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} p g _ _ eX'));
  let φ₂ :=
    ((Pseudofunctor.StrongTrans.associator map1 n1 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g ((aW ≫ q) ≫ inclV))) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) map1
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} g ((aW ≫ q) ≫ inclV) _ _ celln1)) ≪≫
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) (aW ≫ inclW) _ _
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p g _ _ eX')));
  (map1 ≫ n1) ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g ((aW ≫ q) ≫ inclV)).hom =
    (α_ (map1 ≫ n1) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g ((aW ≫ q) ≫ inclV)) g).inv ≫ φ₁.hom ▷ g ≫ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g ((aW ≫ q) ≫ inclV)).hom ≫
      φ₂.inv ▷ ((aW ≫ q) ≫ inclV) ≫ (α_ (map1 ≫ n1) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g ((aW ≫ q) ≫ inclV)) ((aW ≫ q) ≫ inclV)).hom := by
  subst heX'
  ext b k
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
    TauCeti.Stack.twoFiberProduct.liftIso_hom,
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    CategoryTheory.Cat.whiskerLeft_app, CategoryTheory.Cat.whiskerRight_app,
    CategoryTheory.Cat.associator_hom_app, CategoryTheory.Cat.associator_inv_app,
    Iso.refl_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_inv, Bicategory.whiskerLeftIso_inv,
    Bicategory.comp_whiskerRight, Bicategory.comp_whiskerLeft,
    Bicategory.whiskerLeft_comp, Bicategory.whisker_exchange,
    Iso.hom_inv_id, Iso.inv_hom_id,
    Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id,
    CategoryTheory.Category.assoc, ← Functor.map_comp]
  simp only [Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Cat.Hom.comp_toFunctor,
    CategoryTheory.Functor.comp_obj, CategoryTheory.Cat.associator_hom,
    CategoryTheory.Cat.associator_inv, CategoryTheory.Cat.whiskerLeft_toNatTrans,
    CategoryTheory.Functor.whiskerLeft_app, Iso.trans_inv, Bicategory.whiskerLeftIso_inv,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Bicategory.whiskerRight_comp,
    CategoryTheory.Cat.Hom.toNatTrans_comp, CategoryTheory.Cat.whiskerRight_toNatTrans,
    CategoryTheory.NatTrans.comp_app, CategoryTheory.Functor.whiskerRight_app,
    TauCeti.Stack.twoFiberProduct.liftApp_obj_iso, TauCeti.Stack.twoFiberProduct.liftIso_hom,
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app, ← Functor.map_comp,
    CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp,
    CategoryTheory.Category.comp_id]
  have hlcF : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d : K ⟶ G)
      (e : c₁ ≫ α ≅ d ≫ β) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj X),
      ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} α β c₁ d e).hom.as.app X).toNatTrans.app k = 𝟙 _ :=
    fun α β c₁ d e X k => rfl
  have hlcS : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d : K ⟶ G)
      (e : c₁ ≫ α ≅ d ≫ β) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj X),
      ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} α β c₁ d e).hom.as.app X).toNatTrans.app k = 𝟙 _ :=
    fun α β c₁ d e X k => rfl
  have hlcFi : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d : K ⟶ G)
      (e : c₁ ≫ α ≅ d ≫ β) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj X),
      ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} α β c₁ d e).inv.as.app X).toNatTrans.app k = 𝟙 _ :=
    fun α β c₁ d e X k => rfl
  have hlcSi : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d : K ⟶ G)
      (e : c₁ ≫ α ≅ d ≫ β) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj X),
      ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} α β c₁ d e).inv.as.app X).toNatTrans.app k = 𝟙 _ :=
    fun α β c₁ d e X k => rfl
  have hliftiso : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d : K ⟶ G)
      (e : c₁ ≫ α ≅ d ≫ β) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj X),
      (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β c₁ d e).app X).toFunctor.obj k).iso.hom =
        ((e.hom.as.app X).toNatTrans.app k) :=
    fun α β c₁ d e X k => rfl
  have hassoc : ∀ {F G H K : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K)
      (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : F.obj X),
      (((Pseudofunctor.StrongTrans.associator f g h).hom.as.app X).toNatTrans.app k) = 𝟙 _ :=
    fun f g h X k => rfl
  have hliftisoi : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d : K ⟶ G)
      (e : c₁ ≫ α ≅ d ≫ β) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj X),
      (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β c₁ d e).app X).toFunctor.obj k).iso.inv =
        ((e.inv.as.app X).toNatTrans.app k) :=
    fun α β c₁ d e X k => rfl
  have hfstobj : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj X),
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β).app X).toFunctor.obj k = k.fst :=
    fun α β X k => rfl
  have hsndobj : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj X),
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β).app X).toFunctor.obj k = k.snd :=
    fun α β X k => rfl
  have hliftfst : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d : K ⟶ G)
      (e : c₁ ≫ α ≅ d ≫ β) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj X),
      (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β c₁ d e).app X).toFunctor.obj k).fst =
        ((c₁.app X).toFunctor.obj k) :=
    fun α β c₁ d e X k => rfl
  have hliftsnd : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d : K ⟶ G)
      (e : c₁ ≫ α ≅ d ≫ β) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj X),
      (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β c₁ d e).app X).toFunctor.obj k).snd =
        ((d.app X).toFunctor.obj k) :=
    fun α β c₁ d e X k => rfl
  have hassoci : ∀ {F G H K : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K)
      (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : F.obj X),
      (((Pseudofunctor.StrongTrans.associator f g h).inv.as.app X).toNatTrans.app k) = 𝟙 _ :=
    fun f g h X k => rfl
  simp only [hliftiso, hliftisoi, hfstobj, hsndobj, hliftfst, hliftsnd, hassoc, hassoci, hlcF, hlcS, hlcFi, hlcSi, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_id,
    CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp,
    CategoryTheory.Category.assoc]
  simp [hliftiso, hliftisoi, hfstobj, hsndobj, hliftfst, hliftsnd, hassoc, hassoci,
    hlcF, hlcS, hlcFi, hlcSi]
  have hcancel : ∀ x, (hqiso.hom.as.app b).toNatTrans.app x ≫ (hqiso.inv.as.app b).toNatTrans.app x = 𝟙 _ := fun x => by
    have h1 : hqiso.hom ≫ hqiso.inv = 𝟙 _ := hqiso.hom_inv_id
    have h2 := congrArg (fun t => ((t.as.app b).toNatTrans.app x)) h1
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.homCategory_id_as_app] at h2
    simpa using h2
  erw [hliftisoi]
  simp [hcancel]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  exact hcancel _



set_option backward.isDefEq.respectTransparency false in
/-- The pasting composite `map1 ≫ n1` is invertible 2-isomorphic to the
identity 1-cell on `Y' ×_Y U_W` (not strictly equal to it): `n1` is an
inverse up to that invertible 2-cell of the pasting map
`Y' ×_Y U_W → X' ×_X U_W`. Step of `pastingBetaRepEtaleAux`. -/
private theorem pastingMap1CompIsoAux {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hqiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.W.toStack.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (q.left.vcomp (V.W.inclusionOver Y).left)
      ((W.W.inclusionOver X).left.vcomp p.left))
    (U_W : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (eX' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))) (G := Y.X.toSchPseudofunctor))
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) ≫ (aW ≫ (W.W.inclusionOver X).left)) ≫ p.left)
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) ≫ g.left))
    (heX' : eX' = ((Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) (aW ≫ (W.W.inclusionOver X).left) p.left) ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) (Pseudofunctor.StrongTrans.associator aW (W.W.inclusionOver X).left p.left)) ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) aW hqiso.symm)) ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) (Pseudofunctor.StrongTrans.associator aW q.left (V.W.inclusionOver Y).left).symm) ≪≫ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)).symm)) :
    ∃ (n1 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)).StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)))
      (celln1 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left))) (G := Y.X.toSchPseudofunctor))
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left)) ≫ g.left) ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) ≫ ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))),
      n1 = TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left)) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) celln1 ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))) (G := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))))
        (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) ≫ (aW ≫ (W.W.inclusionOver X).left)) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) eX') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left _ _ eX'))) ≫ n1) (𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)))) := by
  let celln1 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left))) (G := Y.X.toSchPseudofunctor))
    (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left)) ≫ g.left) ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) ≫ ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) :=
    ((Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left) g.left) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left))
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p.left g.left).symm) ≪≫
      (Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) p.left).symm ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) p.left) ≪≫
      (Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) (aW ≫ (W.W.inclusionOver X).left) p.left) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left))
        (Pseudofunctor.StrongTrans.associator aW (W.W.inclusionOver X).left p.left)) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left))
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) aW hqiso.symm)) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left))
        (Pseudofunctor.StrongTrans.associator aW q.left (V.W.inclusionOver Y).left).symm))
  let φ₁ :=
    ((Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) ≫ (aW ≫ (W.W.inclusionOver X).left)) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) eX') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left _ _ eX')) (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left) ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left)) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) celln1) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) ≫ (aW ≫ (W.W.inclusionOver X).left)) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) eX') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left _ _ eX'))
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left) _ _ celln1)) ≪≫
      (Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) ≫ (aW ≫ (W.W.inclusionOver X).left)) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) eX') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left _ _ eX')) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left)).symm ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left) _ _
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left _ _ eX')) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left)) ≪≫
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} p.left g.left _ _ eX'))
  let φ₂ :=
    ((Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) ≫ (aW ≫ (W.W.inclusionOver X).left)) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) eX') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left _ _ eX')) (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left) ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left)) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) celln1) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) ≫ (aW ≫ (W.W.inclusionOver X).left)) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) eX') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left _ _ eX'))
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left) _ _ celln1)) ≪≫
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left) _ _
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left _ _ eX')))
  refine ⟨TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left)) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left) (aW ≫ (W.W.inclusionOver X).left)) celln1, celln1, rfl, ⟨?_⟩⟩
  have hφ := pastingPhiCellGeneral (p := p.left) (g := g.left) (inclW := (W.W.inclusionOver X).left)
    (inclV := (V.W.inclusionOver Y).left) (q := q.left) (aW := aW) hqiso eX' heX'
  have hψ : (𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))) ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)).hom =
      (α_ (𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) g.left).inv ≫ (λ_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))).hom ▷ g.left ≫ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)).hom ≫
        (λ_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))).inv ▷ ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left) ≫ (α_ (𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)).hom := by
    simp
  exact TauCeti.Stack.twoFiberProduct.isoMk g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)
    (φ₁ ≪≫ (λ_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))).symm) (φ₂ ≪≫ (λ_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))).symm)
    (twoFiberProductIsoMkCellAux g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left) (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left)) φ₁ φ₂ (λ_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))) (λ_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW ≫ q.left) ≫ (V.W.inclusionOver Y).left))) hφ hψ)

set_option backward.isDefEq.respectTransparency false in
/-- The lift `β` of `pastingBetaRepEtaleAux` is representable étale: it
factors as the pasting isomorphism `Y' ×_Y U_W ≅ X' ×_X U_W` followed by
the base change of the chart `aW`. Step of `pastingBetaRepEtaleAux`. -/
private theorem pastingBetaRepEtaleOfCellsAux {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hqiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.W.toStack.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (q.left.vcomp (V.W.inclusionOver Y).left)
      ((W.W.inclusionOver X).left.vcomp p.left))
    (U_W : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (haW : IsRepresentableWith (HoldsViaSome @Etale) aW)
    (eX' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))) (G := Y.X.toSchPseudofunctor))
      ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))).vcomp (aW.vcomp (W.W.inclusionOver X).left)).vcomp p.left)
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))).vcomp g.left))
    (heX' : eX' = ((Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)) (aW.vcomp (W.W.inclusionOver X).left) p.left) ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)) (Pseudofunctor.StrongTrans.associator aW (W.W.inclusionOver X).left p.left)) ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)) (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) aW hqiso.symm)) ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)) (Pseudofunctor.StrongTrans.associator aW q.left (V.W.inclusionOver Y).left).symm) ≪≫ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)).symm)) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
        (W.W.inclusionOver X).left
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))).vcomp (aW.vcomp (W.W.inclusionOver X).left)) ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))) eX')
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))).vcomp aW)
        ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left
            _ _ eX') ≪≫
          (Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)) aW (W.W.inclusionOver X).left).symm)) := by
  let iW := (W.W.inclusionOver X).left
  let iV := (V.W.inclusionOver Y).left
  let sA := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp iV)
  let fA := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW.vcomp q.left).vcomp iV)
  let πX' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left
  let β1 := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
    (sA.vcomp (aW.vcomp iW)) fA eX'
  let cellβ := (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left
      (sA.vcomp (aW.vcomp iW)) fA eX') ≪≫
    (Pseudofunctor.StrongTrans.associator sA aW iW).symm
  let β := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} πX' iW β1 (sA.vcomp aW) cellβ
  let rB := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πX' iW
  let eβ : β ≫ rB ≅ sA ≫ aW :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} πX' iW β1 (sA.vcomp aW) cellβ
  let Φ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} rB aW β sA eβ
  have hB : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} πX' iW) := by
    intro T
    have hX' : IsGroupoid
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left g.left).obj ⟨Opposite.op T⟩) := by
      refine ⟨fun {x y} k => ?_⟩
      exact (Limits.CategoricalPullback.isIso_iff _ _ k).mpr
        ⟨(X.X.isGroupoid T).all_isIso k.fst, (Y'.X.isGroupoid T).all_isIso k.snd⟩
    refine ⟨fun {x y} k => ?_⟩
    exact (Limits.CategoricalPullback.isIso_iff _ _ k).mpr
      ⟨hX'.all_isIso k.fst, (W.W.toStack.isGroupoid T).all_isIso k.snd⟩
  have : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, ((Φ.app b).toFunctor).IsEquivalence := by
    intro ⟨b⟩
    have hq_hom_inv : ∀ w : W.W.toStack.toSchPseudofunctor.obj ⟨b⟩,
        (hqiso.hom.as.app ⟨b⟩).toNatTrans.app w ≫ (hqiso.inv.as.app ⟨b⟩).toNatTrans.app w = 𝟙 _ :=
      fun w => congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app w) hqiso.hom_inv_id
    have hq_inv_hom : ∀ w : W.W.toStack.toSchPseudofunctor.obj ⟨b⟩,
        (hqiso.inv.as.app ⟨b⟩).toNatTrans.app w ≫ (hqiso.hom.as.app ⟨b⟩).toNatTrans.app w = 𝟙 _ :=
      fun w => congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app w) hqiso.inv_hom_id
    have hΦ_iso : ∀ k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left
        ((aW.vcomp q.left).vcomp iV)).obj ⟨b⟩,
        (((Φ.app ⟨b⟩).toFunctor.obj k).iso.hom) = 𝟙 _ :=
      fun _ => rfl
    have hβ_iso : ∀ k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left
        ((aW.vcomp q.left).vcomp iV)).obj ⟨b⟩,
        (((Φ.app ⟨b⟩).toFunctor.obj k).fst.iso.hom) = 𝟙 _ := fun _ => by
      change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      exact Category.id_comp _
    have hβ1_iso : ∀ k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left
        ((aW.vcomp q.left).vcomp iV)).obj ⟨b⟩,
        (((Φ.app ⟨b⟩).toFunctor.obj k).fst.fst.iso.hom) =
          (hqiso.inv.as.app ⟨b⟩).toNatTrans.app ((aW.app ⟨b⟩).toFunctor.obj k.snd) ≫ k.iso.inv := by
      intro k
      have h0 : (((Φ.app ⟨b⟩).toFunctor.obj k).fst.fst.iso.hom) =
          (eX'.hom.as.app ⟨b⟩).toNatTrans.app k := rfl
      rw [h0, heX']
      change 𝟙 _ ≫ 𝟙 _ ≫
        (hqiso.inv.as.app ⟨b⟩).toNatTrans.app ((aW.app ⟨b⟩).toFunctor.obj k.snd) ≫
        𝟙 _ ≫ k.iso.inv = _
      simp only [Category.id_comp]
    have hFaithful : ((Φ.app ⟨b⟩).toFunctor).Faithful := by
      refine ⟨?_⟩
      intro k k' φ₁ φ₂ h
      apply Limits.CategoricalPullback.hom_ext
      · exact congrArg (fun θ => θ.fst.fst.snd) h
      · exact congrArg (fun θ => θ.snd) h
    have hFull : ((Φ.app ⟨b⟩).toFunctor).Full := by
      refine ⟨?_⟩
      intro k k' σ
      have h_snd : σ.fst.snd = (aW.app ⟨b⟩).toFunctor.map σ.snd := by
        have h := σ.w
        rw [hΦ_iso k', hΦ_iso k] at h
        change σ.fst.snd ≫ 𝟙 _ = 𝟙 _ ≫ (aW.app ⟨b⟩).toFunctor.map σ.snd at h
        rw [Category.comp_id, Category.id_comp] at h
        exact h
      have h_fst_fst : σ.fst.fst.fst =
          (iW.app ⟨b⟩).toFunctor.map ((aW.app ⟨b⟩).toFunctor.map σ.snd) := by
        have h := σ.fst.w
        rw [hβ_iso k', hβ_iso k] at h
        change σ.fst.fst.fst ≫ 𝟙 _ = 𝟙 _ ≫ (iW.app ⟨b⟩).toFunctor.map σ.fst.snd at h
        rw [Category.comp_id, Category.id_comp, h_snd] at h
        exact h
      have h_w : (g.left.app ⟨b⟩).toFunctor.map σ.fst.fst.snd ≫ k'.iso.hom =
          k.iso.hom ≫ (((aW.vcomp q.left).vcomp iV).app ⟨b⟩).toFunctor.map σ.snd := by
        have h1 := σ.fst.fst.w
        rw [hβ1_iso k', hβ1_iso k, h_fst_fst] at h1
        have hnat : (p.left.app ⟨b⟩).toFunctor.map
              ((iW.app ⟨b⟩).toFunctor.map ((aW.app ⟨b⟩).toFunctor.map σ.snd)) ≫
            (hqiso.inv.as.app ⟨b⟩).toNatTrans.app ((aW.app ⟨b⟩).toFunctor.obj k'.snd) =
          (hqiso.inv.as.app ⟨b⟩).toNatTrans.app ((aW.app ⟨b⟩).toFunctor.obj k.snd) ≫
            (((aW.vcomp q.left).vcomp iV).app ⟨b⟩).toFunctor.map σ.snd :=
          (hqiso.inv.as.app ⟨b⟩).toNatTrans.naturality ((aW.app ⟨b⟩).toFunctor.map σ.snd)
        have h2 : (hqiso.inv.as.app ⟨b⟩).toNatTrans.app ((aW.app ⟨b⟩).toFunctor.obj k.snd) ≫
              ((((aW.vcomp q.left).vcomp iV).app ⟨b⟩).toFunctor.map σ.snd ≫ k'.iso.inv) =
            (hqiso.inv.as.app ⟨b⟩).toNatTrans.app ((aW.app ⟨b⟩).toFunctor.obj k.snd) ≫
              (k.iso.inv ≫ (g.left.app ⟨b⟩).toFunctor.map σ.fst.fst.snd) := by
          rw [← Category.assoc, ← hnat, Category.assoc, h1, Category.assoc]
        have h3 : (((aW.vcomp q.left).vcomp iV).app ⟨b⟩).toFunctor.map σ.snd ≫ k'.iso.inv =
            k.iso.inv ≫ (g.left.app ⟨b⟩).toFunctor.map σ.fst.fst.snd := by
          have h4 := congrArg
            ((hqiso.hom.as.app ⟨b⟩).toNatTrans.app ((aW.app ⟨b⟩).toFunctor.obj k.snd) ≫ ·) h2
          simp only [← Category.assoc, hq_hom_inv, Category.id_comp] at h4
          exact h4
        calc (g.left.app ⟨b⟩).toFunctor.map σ.fst.fst.snd ≫ k'.iso.hom
            = k.iso.hom ≫ (k.iso.inv ≫ (g.left.app ⟨b⟩).toFunctor.map σ.fst.fst.snd) ≫
                k'.iso.hom := by
              simp only [Category.assoc, Iso.hom_inv_id_assoc]
          _ = k.iso.hom ≫
              ((((aW.vcomp q.left).vcomp iV).app ⟨b⟩).toFunctor.map σ.snd ≫ k'.iso.inv) ≫
              k'.iso.hom := by
              rw [← h3]
          _ = k.iso.hom ≫ (((aW.vcomp q.left).vcomp iV).app ⟨b⟩).toFunctor.map σ.snd := by
              simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      refine ⟨{ fst := σ.fst.fst.snd, snd := σ.snd, w := h_w }, ?_⟩
      apply Limits.CategoricalPullback.hom_ext
      · apply Limits.CategoricalPullback.hom_ext
        · apply Limits.CategoricalPullback.hom_ext
          · exact h_fst_fst.symm
          · rfl
        · exact h_snd.symm
      · rfl
    have hEssSurj : ((Φ.app ⟨b⟩).toFunctor).EssSurj := by
      refine ⟨?_⟩
      intro y
      let hqObj (w : W.W.toStack.toSchPseudofunctor.obj ⟨b⟩) :
          (iV.app ⟨b⟩).toFunctor.obj ((q.left.app ⟨b⟩).toFunctor.obj w) ≅
            (p.left.app ⟨b⟩).toFunctor.obj ((iW.app ⟨b⟩).toFunctor.obj w) :=
        { hom := (hqiso.hom.as.app ⟨b⟩).toNatTrans.app w
          inv := (hqiso.inv.as.app ⟨b⟩).toNatTrans.app w
          hom_inv_id := hq_hom_inv w
          inv_hom_id := hq_inv_hom w }
      let kIso : (g.left.app ⟨b⟩).toFunctor.obj y.fst.fst.snd ≅
          (((aW.vcomp q.left).vcomp iV).app ⟨b⟩).toFunctor.obj y.snd :=
        y.fst.fst.iso.symm ≪≫
          (p.left.app ⟨b⟩).toFunctor.mapIso y.fst.iso ≪≫
          (p.left.app ⟨b⟩).toFunctor.mapIso ((iW.app ⟨b⟩).toFunctor.mapIso y.iso) ≪≫
          (hqObj ((aW.app ⟨b⟩).toFunctor.obj y.snd)).symm
      let k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left
          ((aW.vcomp q.left).vcomp iV)).obj ⟨b⟩ :=
        ⟨y.fst.fst.snd, y.snd, kIso⟩
      let eX : (((Φ.app ⟨b⟩).toFunctor.obj k).fst.fst.fst) ≅ y.fst.fst.fst :=
        (iW.app ⟨b⟩).toFunctor.mapIso y.iso.symm ≪≫ y.fst.iso.symm
      have hwX' : (p.left.app ⟨b⟩).toFunctor.map eX.hom ≫ y.fst.fst.iso.hom =
          (((Φ.app ⟨b⟩).toFunctor.obj k).fst.fst.iso.hom) ≫
            (g.left.app ⟨b⟩).toFunctor.map (Iso.refl y.fst.fst.snd).hom := by
        rw [hβ1_iso k]
        simp only [k, kIso, eX, hqObj, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          Iso.refl_hom, Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
        rw [← Category.assoc ((hqiso.inv.as.app ⟨b⟩).toNatTrans.app _), hq_inv_hom,
          Category.id_comp, (g.left.app ⟨b⟩).toFunctor.map_id y.fst.fst.snd]
        erw [Category.comp_id]
      let eX'Obj : (((Φ.app ⟨b⟩).toFunctor.obj k).fst.fst) ≅ y.fst.fst :=
        Limits.CategoricalPullback.mkIso eX (Iso.refl y.fst.fst.snd) hwX'
      have hwB : (πX'.app ⟨b⟩).toFunctor.map eX'Obj.hom ≫ y.fst.iso.hom =
          (((Φ.app ⟨b⟩).toFunctor.obj k).fst.iso.hom) ≫
            (iW.app ⟨b⟩).toFunctor.map y.iso.symm.hom := by
        rw [hβ_iso k]
        change ((iW.app ⟨b⟩).toFunctor.map y.iso.inv ≫ y.fst.iso.inv) ≫ y.fst.iso.hom =
          𝟙 _ ≫ (iW.app ⟨b⟩).toFunctor.map y.iso.inv
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      let eBObj : (((Φ.app ⟨b⟩).toFunctor.obj k).fst) ≅ y.fst :=
        Limits.CategoricalPullback.mkIso eX'Obj y.iso.symm hwB
      have hwP : (rB.app ⟨b⟩).toFunctor.map eBObj.hom ≫ y.iso.hom =
          (((Φ.app ⟨b⟩).toFunctor.obj k).iso.hom) ≫
            (aW.app ⟨b⟩).toFunctor.map (Iso.refl y.snd).hom := by
        rw [hΦ_iso k]
        change y.iso.inv ≫ y.iso.hom = 𝟙 _ ≫ (aW.app ⟨b⟩).toFunctor.map (𝟙 y.snd)
        rw [Iso.inv_hom_id, Category.id_comp, (aW.app ⟨b⟩).toFunctor.map_id y.snd]
      exact ⟨k, ⟨Limits.CategoricalPullback.mkIso eBObj (Iso.refl y.snd) hwP⟩⟩
    exact ⟨hFaithful, hFull, hEssSurj⟩
  have hRepFst : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} rB aW) :=
    isRepresentableEtale_twoFiberProduct_fst haW hB rB
  have hRepComp : IsRepresentableWith (HoldsViaSome @Etale)
      (Φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} rB aW)) := by
    have h := hRepFst.comp_equivalence Φ.equivalenceOfIsEquivalence
    rwa [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h
  exact isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} rB aW β sA eβ) hRepComp

/-- The pasting map `Y' ×_Y U_W → X' ×_X W` induced by the chart `aW` is
representable étale: it is the explicit lift with cells built from `hqiso`,
and its two cells are exported for the coherence check in
`canonicalChartRepEtaleAux`. Step of `canonicalChartRepEtaleAux`. -/
private theorem pastingBetaRepEtaleAux {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hqiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.W.toStack.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (q.left.vcomp (V.W.inclusionOver Y).left)
      ((W.W.inclusionOver X).left.vcomp p.left))
    (U_W : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (haW : IsRepresentableWith (HoldsViaSome @Etale) aW) :
    ∃ (eX' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))) (G := Y.X.toSchPseudofunctor))
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)).vcomp (aW.vcomp (W.W.inclusionOver X).left)).vcomp p.left)
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)).vcomp g.left))
      (eβ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))) (G := X.X.toSchPseudofunctor))
        (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)).vcomp (aW.vcomp (W.W.inclusionOver X).left)) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)) eX')).vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left))
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)).vcomp aW).vcomp (W.W.inclusionOver X).left)),
      IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
          (W.W.inclusionOver X).left (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)).vcomp (aW.vcomp (W.W.inclusionOver X).left)) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)) eX') ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)).vcomp aW) eβ) ∧
      eX'.hom = ((Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)) (aW.vcomp (W.W.inclusionOver X).left) p.left) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))
            (Pseudofunctor.StrongTrans.associator aW (W.W.inclusionOver X).left p.left)) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) aW hqiso.symm)) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))
            (Pseudofunctor.StrongTrans.associator aW q.left (V.W.inclusionOver Y).left).symm) ≪≫
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left
            ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)).symm).hom ∧
      eβ.hom = ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left
          _ _ eX') ≪≫
        (Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)) aW
          (W.W.inclusionOver X).left).symm).hom := by
  set eX' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))) (G := Y.X.toSchPseudofunctor))
      ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))).vcomp (aW.vcomp (W.W.inclusionOver X).left)).vcomp p.left)
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))).vcomp g.left) :=
    ((Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)) (aW.vcomp (W.W.inclusionOver X).left) p.left) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))
        (Pseudofunctor.StrongTrans.associator aW (W.W.inclusionOver X).left p.left)) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) aW hqiso.symm)) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))
        (Pseudofunctor.StrongTrans.associator aW q.left (V.W.inclusionOver Y).left).symm) ≪≫
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left
        ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)).symm) with heX'def
  set β1 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left g.left) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))).vcomp (aW.vcomp (W.W.inclusionOver X).left)) ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))) eX' with hβ1def
  set eβ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))) (G := X.X.toSchPseudofunctor))
      ((β1.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)))
      ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))).vcomp aW).vcomp (W.W.inclusionOver X).left) :=
    ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p.left g.left
        _ _ eX') ≪≫
      (Pseudofunctor.StrongTrans.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left)) aW (W.W.inclusionOver X).left).symm) with heβdef
  have hβrep : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
        (W.W.inclusionOver X).left β1 (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left ((aW.vcomp q.left).vcomp (V.W.inclusionOver Y).left))).vcomp aW) eβ) := by
    exact pastingBetaRepEtaleOfCellsAux p g W V q hqiso U_W aW haW eX' heX'def
  exact ⟨eX', eβ, hβrep, rfl, rfl⟩

/-- Component iso for the second projection of a composite of three maps,
from the component isos of the factors. Step of `canonicalChartRepEtaleAux`. -/
private def compSndIsoAux {A B C D D' B' : SchPseudofunctor.{u}}
    {d : A.StrongTrans B} {m : B.StrongTrans C} {β : C.StrongTrans D}
    {sD : D.StrongTrans D'} {sC : C.StrongTrans B'} {sB : B.StrongTrans B'}
    {ψs : A.StrongTrans B'} {a : B'.StrongTrans D'}
    (hd : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := A) (G := B'))
      (d.vcomp sB) ψs)
    (hm : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := B) (G := B'))
      (m.vcomp sC) sB)
    (hβ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := C) (G := D'))
      (β.vcomp sD) (sC.vcomp a)) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := A) (G := D'))
      (((d.vcomp m).vcomp β).vcomp sD) (ψs.vcomp a) :=
  (Pseudofunctor.StrongTrans.associator (d.vcomp m) β sD) ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (d.vcomp m) hβ) ≪≫
    (Pseudofunctor.StrongTrans.associator (d.vcomp m) sC a).symm ≪≫
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (Pseudofunctor.StrongTrans.associator d m sC) a) ≪≫
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) d hm) a) ≪≫
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hd a)

/-- Component iso for the first projection, followed by a further projection,
of a composite of three maps, from the component isos of the factors. Step of
`canonicalChartRepEtaleAux`. -/
private def compFstIsoAux {A B C D E F L H : SchPseudofunctor.{u}}
    {d : A.StrongTrans B} {m : B.StrongTrans C} {β : C.StrongTrans D}
    {F' : D.StrongTrans E} {Fp : E.StrongTrans F} {sC : C.StrongTrans L}
    {aW : L.StrongTrans H} {incl : H.StrongTrans F} {sB : B.StrongTrans L}
    {ψs : A.StrongTrans L} {r : A.StrongTrans E}
    (hd : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := A) (G := L))
      (d.vcomp sB) ψs)
    (hm : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := B) (G := L))
      (m.vcomp sC) sB)
    (hβ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := C) (G := F))
      ((β.vcomp F').vcomp Fp) ((sC.vcomp aW).vcomp incl))
    (hr : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := A) (G := F))
      (r.vcomp Fp) ((ψs.vcomp aW).vcomp incl)) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := A) (G := F))
      ((((d.vcomp m).vcomp β).vcomp F').vcomp Fp) (r.vcomp Fp) :=
  (Pseudofunctor.StrongTrans.associator ((d.vcomp m).vcomp β) F' Fp) ≪≫
    (Pseudofunctor.StrongTrans.associator (d.vcomp m) β (F'.vcomp Fp)) ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (d.vcomp m)
      (Pseudofunctor.StrongTrans.associator β F' Fp).symm) ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (d.vcomp m) hβ) ≪≫
    (Pseudofunctor.StrongTrans.associator (d.vcomp m) (sC.vcomp aW) incl).symm ≪≫
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      ((Pseudofunctor.StrongTrans.associator (d.vcomp m) sC aW).symm ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Pseudofunctor.StrongTrans.associator d m sC) aW) ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) d hm) aW) ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hd aW)) incl) ≪≫
    hr.symm

/-- Component iso for the first projection, followed by the second projection
of the target fibre product, of a composite of three maps, from the component
isos of the factors. Step of `canonicalChartRepEtaleAux`. -/
private def compSndFstIsoAux {A B C D E K L M : SchPseudofunctor.{u}}
    {d : A.StrongTrans B} {m : B.StrongTrans C} {β : C.StrongTrans D}
    {F' : D.StrongTrans E} {Sp : E.StrongTrans M} {sC : C.StrongTrans M}
    {sB : B.StrongTrans K} {ach : K.StrongTrans L} {achFst : L.StrongTrans M}
    {fs : A.StrongTrans K} {t : A.StrongTrans M} {r : A.StrongTrans E}
    (hdF : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := A) (G := K))
      (d.vcomp sB) fs)
    (hm : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := B) (G := M))
      (m.vcomp sC) (sB.vcomp (ach.vcomp achFst)))
    (hβ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := C) (G := M))
      ((β.vcomp F').vcomp Sp) sC)
    (htail : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := A) (G := M))
      (fs.vcomp (ach.vcomp achFst)) t)
    (hr : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := A) (G := M))
      (r.vcomp Sp) t) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := A) (G := M))
      ((((d.vcomp m).vcomp β).vcomp F').vcomp Sp) (r.vcomp Sp) :=
  (Pseudofunctor.StrongTrans.associator ((d.vcomp m).vcomp β) F' Sp) ≪≫
    (Pseudofunctor.StrongTrans.associator (d.vcomp m) β (F'.vcomp Sp)) ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (d.vcomp m)
      (Pseudofunctor.StrongTrans.associator β F' Sp).symm) ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (d.vcomp m) hβ) ≪≫
    (Pseudofunctor.StrongTrans.associator d m sC) ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) d hm) ≪≫
    (Pseudofunctor.StrongTrans.associator d sB (ach.vcomp achFst)).symm ≪≫
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hdF
      (ach.vcomp achFst)) ≪≫
    htail ≪≫ hr.symm

open TauCeti.Stack.twoFiberProduct (liftCompFst liftCompSnd)
open Bicategory (whiskerLeftIso whiskerRightIso)

/-- The comparison with the product in the opposite order uses the inverse
of the given square, including its specified gluing. -/
private theorem chartSwappedLiftEquivalence {A H V C : SchPseudofunctor.{u}}
    {a : A ⟶ V} {b : H ⟶ V} {f : C ⟶ A} {k : C ⟶ H}
    (sq : TwoCartesianSquareAt b a k f) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a b f k sq.comm.symm).app T).toFunctor.IsEquivalence := by
  have he := twoCartesianSquareAt_lift_app_isEquivalence sq.square k f
    sq.apex_eq sq.fst_heq sq.snd_heq T
  rw [TwoCartesianSquareAt.mk_eq, twoFibreProductLift_app_eq_squareComparison] at he
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} b a k f sq.comm).app T).toFunctor
  have hL : L.IsEquivalence := by
    let e : (k ≫ b).app T ≅ (f ≫ a).app T :=
      ⟨sq.comm.hom.as.app T, sq.comm.inv.as.app T,
        congrArg (fun η => η.as.app T) sq.comm.hom_inv_id,
        congrArg (fun η => η.as.app T) sq.comm.inv_hom_id⟩
    have heq : Pseudofunctor.StrongTrans.isoApp sq.comm T = e :=
      Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom sq.comm T)
    rw [heq] at he
    exact he
  -- On objects this exchanges the two entries and inverts the third.
  exact inferInstanceAs (L ⋙
    ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} b a).app T).toFunctor).IsEquivalence

set_option backward.isDefEq.respectTransparency false in
/-- Compare a precomposed lift with another lift by checking the square
of their two gluing maps at each object. -/
private theorem chartLiftComparison {C D X Y S : SchPseudofunctor.{u}}
    (p : X ⟶ S) (g : Y ⟶ S) (M : C ⟶ D)
    {x : D ⟶ X} {y : D ⟶ Y} {x' : C ⟶ X} {y' : C ⟶ Y}
    (B : x ≫ p ≅ y ≫ g) (E : x' ≫ p ≅ y' ≫ g)
    (e : M ≫ x ≅ x') (e' : M ≫ y ≅ y')
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (c : C.obj T),
      (p.app T).toFunctor.map ((e.hom.as.app T).toNatTrans.app c) ≫
          (E.hom.as.app T).toNatTrans.app c =
        (B.hom.as.app T).toNatTrans.app ((M.app T).toFunctor.obj c) ≫
          (g.app T).toFunctor.map ((e'.hom.as.app T).toNatTrans.app c)) :
    Nonempty (M ≫ TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p g x y B ≅
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p g x' y' E) := by
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk p g
    ((α_ _ _ _) ≪≫ whiskerLeftIso M (liftCompFst p g x y B) ≪≫ e ≪≫
      (liftCompFst p g x' y' E).symm)
    ((α_ _ _ _) ≪≫ whiskerLeftIso M (liftCompSnd p g x y B) ≪≫ e' ≪≫
      (liftCompSnd p g x' y' E).symm) ?_⟩
  ext T c
  change (p.app T).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ (e.hom.as.app T).toNatTrans.app c ≫ 𝟙 _) ≫
      𝟙 _ ≫ (E.hom.as.app T).toNatTrans.app c ≫ 𝟙 _ =
    𝟙 _ ≫ (B.hom.as.app T).toNatTrans.app ((M.app T).toFunctor.obj c) ≫
      𝟙 _ ≫ (g.app T).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ (e'.hom.as.app T).toNatTrans.app c ≫ 𝟙 _)
  simpa only [Category.id_comp, Category.comp_id] using h T c

/-- Cancellation in one fibre. The original chart gluing Z disappears
because the lift through j was chosen over the indicated composite. -/
private theorem chartFibrePasting {W V X Y Y' : Type*}
    [Category* W] [Category* V] [Category* X] [Category* Y] [Category* Y']
    (i : W ⥤ X) (j : V ⥤ Y) (q : W ⥤ V) (p : X ⥤ Y) (g : Y' ⥤ Y)
    (Q : q ⋙ j ≅ i ⋙ p) {w wH : W} {y yA : Y'} {v vA : V}
    (r : w ≅ wH) (u : y ≅ yA) (s : q.obj wH ≅ v) (t : g.obj y ≅ j.obj v)
    (Z : g.obj yA ≅ j.obj vA) (l : vA ⟶ v) (z : g.obj yA ≅ j.obj (q.obj wH))
    (hl : j.map l = Z.inv ≫ g.map u.inv ≫ t.hom)
    (hz : z.hom = Z.hom ≫ j.map (l ≫ s.inv)) :
    p.map (i.map r.inv) ≫ Q.inv.app w ≫ j.map (q.map r.hom) ≫ j.map s.hom ≫ t.inv =
      (Q.inv.app wH ≫ z.inv) ≫ g.map u.inv := by
  have hn : p.map (i.map r.inv) ≫ Q.inv.app w =
      Q.inv.app wH ≫ j.map (q.map r.inv) := Q.inv.naturality r.inv
  have hz' : z.hom = g.map u.inv ≫ t.hom ≫ j.map s.inv := by
    rw [hz, j.map_comp, hl]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, hn, Category.assoc, Category.assoc,
    ← Category.assoc (j.map (q.map r.inv)), ← j.map_comp, ← q.map_comp,
    r.inv_hom_id, q.map_id, j.map_id, Category.id_comp]
  apply congrArg (Q.inv.app wH ≫ ·)
  rw [Iso.eq_inv_comp, hz', Category.assoc, Category.assoc,
    ← Category.assoc (j.map s.inv), ← j.map_comp, s.inv_hom_id, j.map_id,
    Category.id_comp, t.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical chart for the pullback `C`: there is a representable étale
map `C → X' ×_X W` whose first projection is `rC` and whose second projection
is `ψ` followed by `aW`. Use the given square over `V` to base-change
`pA`, then paste with the chart `aH`. Step of
`stack_flat_proper_atlas_pullback_c_etale`. -/
private theorem canonicalChartRepEtaleAux {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (haW : IsRepresentableWith (HoldsViaSome @Etale) aW)
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor)
        (G := V.W.toStack.toSchPseudofunctor))
      (aW.vcomp q.left)
      ((HodgeAtoms.schemeStackMap h).vcomp aV)))
    (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (ρ : U_W ⟶ H)
    (A : Scheme.{u}) (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (φ : A ⟶ U_V)
    (pA : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (hpA : IsRepresentableWith (HoldsViaSome @Etale) pA)
    (hrAiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      rA (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left))))
    (C : Scheme.{u}) (f : C ⟶ A) (ψ : C ⟶ U_W)
    (hpull : CategoryTheory.IsPullback ψ f h φ)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (hrCoh : ∃ (hqiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := W.W.toStack.toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (q.left.vcomp (V.W.inclusionOver Y).left)
        ((W.W.inclusionOver X).left.vcomp p.left))
      (hρiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack U_W).toSchPseudofunctor)
          (G := W.W.toStack.toSchPseudofunctor))
        aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH))
      (hriso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack A).toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (rA.vcomp g.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp
          (aV.vcomp (V.W.inclusionOver Y).left)))
      (sq : TwoCartesianSquareAt (aH.vcomp q.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp aV)
        ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
        (HodgeAtoms.schemeStackMap f)),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C).toSchPseudofunctor)
          (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
        rC (TauCeti.Stack.twoFiberProduct.lift p.left g.left
          ((HodgeAtoms.schemeStackMap ψ).vcomp
            (aW.vcomp (W.W.inclusionOver X).left))
          ((HodgeAtoms.schemeStackMap f).vcomp rA)
          ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
                (W.W.inclusionOver X).left).symm p.left) ≪≫
            (Pseudofunctor.StrongTrans.associator
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
              (W.W.inclusionOver X).left p.left) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqiso.symm) ≪≫
            (Pseudofunctor.StrongTrans.associator
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
              (V.W.inclusionOver Y).left).symm ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap ψ) hρiso) q.left) ≪≫
                (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                    ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap ψ)
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                      aH q.left)) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                    (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
              (V.W.inclusionOver Y).left) ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
              (V.W.inclusionOver Y).left) ≪≫
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
              ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              (HodgeAtoms.schemeStackMap f)
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
                (V.W.inclusionOver Y).left)) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              (HodgeAtoms.schemeStackMap f) hriso.symm) ≪≫
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
              g.left).symm))))
    :
    ∃ mC : (schemeStack C).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} g'.left (W.W.inclusionOver X).left),
      IsRepresentableWith (HoldsViaSome @Etale) mC ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C).toSchPseudofunctor)
          (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
        (mC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
          (W.W.inclusionOver X).left)) rC) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C).toSchPseudofunctor)
          (G := W.W.toStack.toSchPseudofunctor))
        (mC.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g'.left
          (W.W.inclusionOver X).left))
        ((HodgeAtoms.schemeStackMap ψ).vcomp aW)) := by
  obtain ⟨hqiso, hρiso, hriso, sq, ⟨hrCiso⟩⟩ := hrCoh
  obtain ⟨hrA⟩ := hrAiso
  let e1iso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      ((pA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
          (V.W.inclusionOver Y).left)).vcomp (V.W.inclusionOver Y).left)
      (((HodgeAtoms.schemeStackMap φ).vcomp aV).vcomp (V.W.inclusionOver Y).left) :=
    (Pseudofunctor.StrongTrans.associator pA
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
          (V.W.inclusionOver Y).left) (V.W.inclusionOver Y).left) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pA
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left
          (V.W.inclusionOver Y).left).symm) ≪≫
      (Pseudofunctor.StrongTrans.associator pA
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
          (V.W.inclusionOver Y).left) g.left).symm ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hrA.symm g.left) ≪≫
      hriso ≪≫
      (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
        (V.W.inclusionOver Y).left).symm
  obtain ⟨h1iso, hh1iso⟩ := liftModification_closedSubstack Y V.W _ _ e1iso
  let a := (HodgeAtoms.schemeStackMap φ).vcomp aV
  let b := aH.vcomp q.left
  let k := (HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ)
  let F := HodgeAtoms.schemeStackMap f
  let i := (W.W.inclusionOver X).left
  let j := (V.W.inclusionOver Y).left
  let d := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a b F k sq.comm.symm
  have hd : ∀ T, (d.app T).toFunctor.IsEquivalence := chartSwappedLiftEquivalence sq
  obtain ⟨m₀, hm₀, hm, _⟩ := repEtale_twoFiberProduct_lift (g := a) b pA hpA h1iso
    Y'.X.isGroupoid (schemeStack H).isGroupoid
  rw [hm₀, liftM_eq_liftCell] at hm
  let s := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a b
  let t := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a b
  let y := pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left j)
  let m := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g.left (b.vcomp j)
    (t.vcomp y) s (liftMCell b pA h1iso)
  let M := d.vcomp m
  have hM : IsRepresentableWith (HoldsViaSome @Etale) M := by
    have hcomp := hm.comp_equivalence d.equivalenceOfIsEquivalence
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at hcomp
    exact hcomp
  obtain ⟨eX', eβ, hβ, heX', _⟩ := pastingBetaRepEtaleAux p g W V q hqiso H aH haH
  let S := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left (b.vcomp j)
  let P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (b.vcomp j)
  let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left
  let inner := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
    (S.vcomp (aH.vcomp i)) P eX'
  let β := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π i inner (S.vcomp aH) eβ
  let hdS := liftCompSnd.{u + 1, u} a b F k sq.comm.symm
  let hmS := liftCompSnd.{u + 1, u} g.left (b.vcomp j) (t.vcomp y) s (liftMCell b pA h1iso)
  let rback : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor) (G := W.W.toStack.toSchPseudofunctor))
      (k.vcomp aH) ((HodgeAtoms.schemeStackMap ψ).vcomp aW) :=
    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
      (HodgeAtoms.schemeStackMap ρ) aH) ≪≫
    whiskerLeftIso (B := SchPseudofunctor.{u}) (HodgeAtoms.schemeStackMap ψ) hρiso.symm
  rw [hg'proj]
  refine ⟨M.vcomp β, compositionRepresentableEtale M β hM hβ, ?_, ?_⟩
  · -- Remove the outer lift before comparing the two maps into X ×_Y Y'.
    let hS : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor) (G := (schemeStack H).toSchPseudofunctor))
        (M.vcomp S) k :=
      (Pseudofunctor.StrongTrans.associator d m S) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{u}) d hmS ≪≫ hdS
    let e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (M.vcomp (S.vcomp (aH.vcomp i))) ((HodgeAtoms.schemeStackMap ψ).vcomp (aW.vcomp i)) :=
      (Pseudofunctor.StrongTrans.associator M S (aH.vcomp i)).symm ≪≫
      whiskerRightIso (B := SchPseudofunctor.{u}) hS (aH.vcomp i) ≪≫
      (Pseudofunctor.StrongTrans.associator k aH i).symm ≪≫
      whiskerRightIso (B := SchPseudofunctor.{u}) rback i ≪≫
      (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW i)
    let hdP := liftCompFst.{u + 1, u} a b F k sq.comm.symm
    let hmP := liftCompFst.{u + 1, u} g.left (b.vcomp j) (t.vcomp y) s (liftMCell b pA h1iso)
    let e' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor) (G := Y'.X.toSchPseudofunctor))
        (M.vcomp P) (F.vcomp rA) :=
      (Pseudofunctor.StrongTrans.associator d m P) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{u}) d hmP ≪≫
      (Pseudofunctor.StrongTrans.associator d t y).symm ≪≫
      whiskerRightIso (B := SchPseudofunctor.{u}) hdP y ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{u}) F hrA.symm
    refine ⟨(Pseudofunctor.StrongTrans.associator M β (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π i)) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{u}) M (liftCompFst π i inner (S.vcomp aH) eβ) ≪≫
      Classical.choice (chartLiftComparison p.left g.left M eX' _ e e' ?_) ≪≫ hrCiso.symm⟩
    intro T c
    let fc := (F.app T).toFunctor.obj c
    let ψc := ((HodgeAtoms.schemeStackMap ψ).app T).toFunctor.obj c
    let dc := (d.app T).toFunctor.obj c
    let mc := (m.app T).toFunctor.obj dc
    let I := (i.app T).toFunctor
    let J := (j.app T).toFunctor
    let qT := (q.left.app T).toFunctor
    let pT := (p.left.app T).toFunctor
    let gT := (g.left.app T).toFunctor
    let Q : qT ⋙ J ≅ I ⋙ pT := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hqiso T)
    let r := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hρiso T)).app ψc
    let uA := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hrA T)).app fc
    let σ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm T)).app c
    let τ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hriso T)).app fc
    let Z := ((pA.app T).toFunctor.obj fc).iso
    let l := (h1iso.hom.as.app T).toNatTrans.app fc
    let w := (aW.app T).toFunctor.obj ψc
    let wH := (aH.app T).toFunctor.obj ((k.app T).toFunctor.obj c)
    -- The lift through the closed inclusion remembers the map to Y.
    have hl : J.map l = Z.inv ≫ gT.map uA.inv ≫ τ.hom := by
      have hl₀ := congrArg (fun η => (η.as.app T).toNatTrans.app fc) hh1iso
      simp only [uA, τ, Iso.app_inv, Iso.app_hom, Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_inv, Pseudofunctor.StrongTrans.isoApp_hom]
      change J.map l = 𝟙 _ ≫ Z.inv ≫ 𝟙 _ ≫ gT.map ((hrA.inv.as.app T).toNatTrans.app fc) ≫
        (hriso.hom.as.app T).toNatTrans.app fc ≫ 𝟙 _ at hl₀
      simpa only [Category.id_comp, Category.comp_id] using hl₀
    have hz : mc.iso.hom = Z.hom ≫ J.map (l ≫ σ.inv) := by
      simp only [σ, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      exact liftMCell_hom_app b pA h1iso T dc
    have hB : (eX'.hom.as.app T).toNatTrans.app mc = Q.inv.app wH ≫ mc.iso.inv := by
      have hB₀ := congrArg (fun η => (η.as.app T).toNatTrans.app mc) heX'
      simp only [Q, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      change (eX'.hom.as.app T).toNatTrans.app mc =
        𝟙 _ ≫ 𝟙 _ ≫ (hqiso.inv.as.app T).toNatTrans.app wH ≫ 𝟙 _ ≫ mc.iso.inv at hB₀
      simpa only [Category.id_comp] using hB₀
    -- Expand the components of the two projection comparisons and of the
    -- pasted cell from hrCoh. The associators contribute identities.
    have hcell := chartFibrePasting I J qT pT gT Q r uA σ τ Z l mc.iso hl hz
    simp only [Q, r, uA, σ, τ, Iso.app_inv, Iso.app_hom, Cat.Hom.toNatIso_inv,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_inv,
      Pseudofunctor.StrongTrans.isoApp_hom] at hcell hB
    change pT.map (𝟙 _ ≫ ((aH.vcomp i).app T).toFunctor.map
        (𝟙 ((k.app T).toFunctor.obj c) ≫ 𝟙 _ ≫ 𝟙 _) ≫
        𝟙 _ ≫ I.map (𝟙 _ ≫ (hρiso.inv.as.app T).toNatTrans.app ψc) ≫ 𝟙 _) ≫
      (pT.map (𝟙 (I.obj w)) ≫ 𝟙 _ ≫ (hqiso.inv.as.app T).toNatTrans.app w ≫ 𝟙 _ ≫
        J.map (qT.map ((hρiso.hom.as.app T).toNatTrans.app ψc) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        J.map ((sq.comm.hom.as.app T).toNatTrans.app c) ≫
        𝟙 _ ≫ 𝟙 _ ≫ (hriso.inv.as.app T).toNatTrans.app fc ≫ 𝟙 _) =
      (eX'.hom.as.app T).toNatTrans.app mc ≫
        gT.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (y.app T).toFunctor.map (𝟙 fc) ≫
          (hrA.inv.as.app T).toNatTrans.app fc)
    simp only [Category.id_comp, Category.comp_id, hB]
    erw [((aH.vcomp i).app T).toFunctor.map_id ((k.app T).toFunctor.obj c),
      pT.map_id (I.obj w), (y.app T).toFunctor.map_id fc]
    erw [Category.id_comp (I.map ((hρiso.inv.as.app T).toNatTrans.app ψc)),
      Category.id_comp ((hqiso.inv.as.app T).toNatTrans.app w ≫ _),
      Category.id_comp ((hrA.inv.as.app T).toNatTrans.app fc)]
    exact hcell
  · exact ⟨compSndIsoAux hdS hmS (liftCompSnd π i inner (S.vcomp aH) eβ) ≪≫ rback⟩

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The chart `pC` of `flatProperAtlasPullbackCMaps` is representable
étale: with `rC` coherent in the sense exported by
`flatProperAtlasPullbackCMaps` (the lift from the pasted 2-Cartesian
square `(ψρ, f)` over `(aH;q, φ;aV)`), it is determined up to
isomorphism by `rC` and `ψ;aW`, and the canonical lift is obtained
by base change of `pA` along `aH;q` and pasting with `aH`. Step of
`stack_flat_proper_atlas_pullback_c_chart`. -/
@[blueprint "stack_flat_proper_atlas_pullback_c_etale"]
theorem flatProperAtlasPullbackCEtale {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k l : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (V : IntegralClosedSubstack Y)
    (hT : IsInverseImageComponent g V T.1)
    (q : StackOver.Hom (W.1.W.toStackOver X) (V.W.toStackOver Y))
    (hqfac : Nonempty (((show W.1.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from q.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)) ≅
      ((show W.1.W.toStack.toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor from
          (W.1.W.inclusionOver X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left))))
    (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V) (hf : IsFinite h) (hfl : Flat h)
    (e : ℕ)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.1.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (hred : IsReduced U_W) (hint : IsIntegral U_V)
    (hgenV : ∀ η : U_V, η ∈ genericPoints U_V →
      IsSubstackGenericPointImage Y.X V.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
          (aV.vcomp (V.W.inclusionOver Y).left) η))
    (hgenW : ∀ η : U_W, η ∈ genericPoints U_W → h η ∈ genericPoints U_V →
      IsSubstackGenericPointImage X.X W.1.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
          (aW.vcomp (W.1.W.inclusionOver X).left) η))
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (haW : IsRepresentableWith (HoldsViaSome @Etale) aW)
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor)
        (G := V.W.toStack.toSchPseudofunctor))
      (aW.vcomp q.left)
      ((HodgeAtoms.schemeStackMap h).vcomp aV)))
    (hdegW : ∀ (F' : Type u) [Field F']
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.1.W.toStack),
      closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aW t = e)
    (h0e : 0 < e)
    (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.1.W.toStack)
    (ρ : U_W ⟶ H) (m : ℕ) (hm : 0 < m)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (hdegH : ∀ (F' : Type u) [Field F']
      (uH : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.1.W.toStack),
      closure {StackPoints.ofScheme uH (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aH uH = m)
    (hρ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack U_W).toSchPseudofunctor)
      (G := W.1.W.toStack.toSchPseudofunctor))
      aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH)))
    (hfull : IsTwoCartesian (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap h)
      (aH.vcomp q.left) aV) 
    (A : Scheme.{u}) (hAnoeth : IsLocallyNoetherian A) (a : A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (b : U_V) (φ : A ⟶ U_V) (t : ℕ)
    (pA : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (hpt : 0 < t)
    (hpA : IsRepresentableWith (HoldsViaSome @Etale) pA)
    (hrAiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      rA (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left))))
    (haGen : a ∈ genericPoints A)
    (haUnique : ∀ a' : A, IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a') → a' = a)
    (hbGen : b ∈ genericPoints U_V)
    (hφFlat : Flat φ)
    (hφa : φ a = b)
    (hrAcomp : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y.X.toSchPseudofunctor))
      (rA.vcomp g.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp
        (aV.vcomp (V.W.inclusionOver Y).left))))
    (hTgenA : IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (hVgenb : IsSubstackGenericPointImage Y.X V.W
      (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
        (aV.vcomp (V.W.inclusionOver Y).left) b))
    (hdegt : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) = t)    (C : Scheme.{u}) (f : C ⟶ A) (ψ : C ⟶ U_W)
    (hpull : CategoryTheory.IsPullback ψ f h φ)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (pC : (schemeStack C).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g'.left (W.1.W.inclusionOver X).left))
    (hrCfst : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      rC (pC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left))))
    (hrCg' : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
      (rC.vcomp g'.left)
      ((HodgeAtoms.schemeStackMap ψ).vcomp
        (aW.vcomp (W.1.W.inclusionOver X).left))))
    (hrCsnd : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)))
    (hrCoh : ∃ (hqiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := W.1.W.toStack.toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (q.left.vcomp (V.W.inclusionOver Y).left)
        ((W.1.W.inclusionOver X).left.vcomp p.left))
      (hρiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack U_W).toSchPseudofunctor)
          (G := W.1.W.toStack.toSchPseudofunctor))
        aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH))
      (hriso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack A).toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (rA.vcomp g.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp
          (aV.vcomp (V.W.inclusionOver Y).left)))
      (sq : TwoCartesianSquareAt (aH.vcomp q.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp aV)
        ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
        (HodgeAtoms.schemeStackMap f)),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C).toSchPseudofunctor)
          (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
        rC (TauCeti.Stack.twoFiberProduct.lift p.left g.left
          ((HodgeAtoms.schemeStackMap ψ).vcomp
            (aW.vcomp (W.1.W.inclusionOver X).left))
          ((HodgeAtoms.schemeStackMap f).vcomp rA)
          ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
                (W.1.W.inclusionOver X).left).symm p.left) ≪≫
            (Pseudofunctor.StrongTrans.associator
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
              (W.1.W.inclusionOver X).left p.left) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqiso.symm) ≪≫
            (Pseudofunctor.StrongTrans.associator
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
              (V.W.inclusionOver Y).left).symm ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap ψ) hρiso) q.left) ≪≫
                (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                    ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap ψ)
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                      aH q.left)) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                    (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
              (V.W.inclusionOver Y).left) ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
              (V.W.inclusionOver Y).left) ≪≫
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
              ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              (HodgeAtoms.schemeStackMap f)
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
                (V.W.inclusionOver Y).left)) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              (HodgeAtoms.schemeStackMap f) hriso.symm) ≪≫
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
              g.left).symm))))
    :
    IsRepresentableWith (HoldsViaSome @Etale) pC := by
  obtain ⟨mC, hmC, ⟨ιfst⟩, ⟨ιsnd⟩⟩ := canonicalChartRepEtaleAux p g g' hg'proj W.1 V q U_W U_V h
    aW aV haV haW hcomm H aH haH ρ A rA φ pA hpA hrAiso C f ψ hpull rC hrCoh
  obtain ⟨hrCfstIso⟩ := hrCfst
  set θmC := (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ιfst.symm g'.left) ≪≫
    (Pseudofunctor.StrongTrans.associator mC
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left) g'.left) ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mC
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left)) ≪≫
    (Pseudofunctor.StrongTrans.associator mC
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left) (W.1.W.inclusionOver X).left).symm ≪≫
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ιsnd
      (W.1.W.inclusionOver X).left) with hθmC
  set cancelIn := (Pseudofunctor.StrongTrans.associator pC
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left) (W.1.W.inclusionOver X).left) ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pC
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left).symm) ≪≫
    (Pseudofunctor.StrongTrans.associator pC
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left) g'.left).symm ≪≫
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hrCfstIso.symm g'.left) ≪≫
    θmC with hcancelInEq
  obtain ⟨ιsndC, hιsndC⟩ := liftModification_closedSubstack X W.1.W _ _ cancelIn
  have hcancelInv : CategoryTheory.Bicategory.whiskerRight (B := SchPseudofunctor.{u})
      ιsndC.inv (W.1.W.inclusionOver X).left = cancelIn.inv := by
    have hiso : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ιsndC
        (W.1.W.inclusionOver X).left = cancelIn :=
      Iso.ext (by simp only [Bicategory.whiskerRightIso_hom]; exact hιsndC)
    rw [← hiso, Bicategory.whiskerRightIso_inv]
  have hiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := TauCeti.Stack.twoFiberProduct.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left)) mC pC :=
    TauCeti.Stack.twoFiberProduct.isoMk g'.left (W.1.W.inclusionOver X).left
      (ιfst ≪≫ hrCfstIso) (ιsnd ≪≫ ιsndC.symm) (by
        simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          Bicategory.whiskerRightIso_hom,
          Bicategory.whiskerRightIso_inv, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerLeftIso_inv, Bicategory.comp_whiskerRight,
          Bicategory.comp_whiskerLeft, Bicategory.whiskerLeft_comp,
          Iso.hom_inv_id, Iso.inv_hom_id, Bicategory.id_whiskerRight,
          Bicategory.whiskerLeft_id, CategoryTheory.Category.id_comp,
          CategoryTheory.Category.comp_id, CategoryTheory.Category.assoc,
          hcancelInv, hθmC, hcancelInEq]
        conv_rhs => arg 2; arg 2; arg 2; rw [← CategoryTheory.Category.assoc]
        rw [← Bicategory.comp_whiskerRight, Iso.hom_inv_id, Bicategory.id_whiskerRight,
          CategoryTheory.Category.id_comp]
        conv_rhs => arg 2; arg 2; rw [← CategoryTheory.Category.assoc]
        erw [Iso.inv_hom_id]
        rw [CategoryTheory.Category.id_comp]
        conv_rhs => arg 2; rw [← CategoryTheory.Category.assoc]
        rw [← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
          CategoryTheory.Category.id_comp]
        conv_rhs => rw [← CategoryTheory.Category.assoc]
        erw [Iso.hom_inv_id]
        rw [CategoryTheory.Category.id_comp]
        rfl)
  exact isRepresentableWith_of_iso hiso hmC

end HodgeAtoms.Stack
