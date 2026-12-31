module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_affine_line
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product_public.coherentActionTwoFibreProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_affine_line.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_affine_line_zero
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product_public.coherentActionTwoFibreProduct.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.two_cartesian.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.separated_hom_of_presheaf_is_separated
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.section_closed_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_atlas_length_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SheafDescentProperSurjectiveUnconditional
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.AlgebraicGeometry.AffineSpace

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Labels" =>
  Grothendieck ((yonedaGrp.obj Tgrp) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
local notation "DoubleOp" => Functor.toPseudofunctor (CategoryTheory.opOp Labels)
local notation "DoubleUnop" => Functor.toPseudofunctor (CategoryTheory.unopUnop Labels)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the coherent two-fibre-product action along the identity-label section
of the group presheaf gives the two-fibre product of the whiskered transformations. -/
theorem singleObjSection_comp_coherentActionTwoFibreProduct_slice
    {Γ : (Over S)ᵒᵖ ⥤ GrpCat.{u}}
    {F₀ F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A₀ : CoherentGroupPresheafAction Γ F₀}
    {A₁ : CoherentGroupPresheafAction Γ F₁}
    {A₂ : CoherentGroupPresheafAction Γ F₂}
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    Γ.singleObjSection.toFunctor.toPseudofunctor.comp
        (coherentActionTwoFibreProduct.{_, _, u, u + 1} Γ f g) =
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Γ.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
        (Γ.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft g) := by
  set J := Γ.singleObjSection.toFunctor.toPseudofunctor
  set act := coherentActionTwoFibreProduct.{_, _, u, u + 1} Γ f g
  let L := Grothendieck (Γ ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
  let Op := (CategoryTheory.opOp L).toPseudofunctor
  let Un := (CategoryTheory.unopUnop L).toPseudofunctor
  have hMapComp :
      ∀ {a b c : LocallyDiscrete (Over S)ᵒᵖ} (φ : a ⟶ b) (ψ : b ⟶ c)
        (h : (J.comp Op).map φ ≫ (J.comp Op).map ψ = (J.comp Op).map (φ ≫ ψ)),
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (Un.whiskerLeft f) (Un.whiskerLeft g)).mapComp'
            ((J.comp Op).map φ) ((J.comp Op).map ψ) ((J.comp Op).map (φ ≫ ψ)) h =
          (TauCeti.Stack.twoFiberProduct.{u + 1, u}
            (((J.comp Op).comp Un).whiskerLeft f)
            (((J.comp Op).comp Un).whiskerLeft g)).mapComp' φ ψ (φ ≫ ψ) rfl := by
    intro a b c φ ψ h
    apply Iso.ext
    ext x
    apply CategoricalPullback.hom_ext
    · rw [TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_fst,
        TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_fst,
        Pseudofunctor.comp_mapComp'_eq_mapComp' Un A₁.action ((J.comp Op).map φ)
          ((J.comp Op).map ψ) ((J.comp Op).map (φ ≫ ψ)) h,
        Pseudofunctor.comp_mapComp'_eq_mapComp' ((J.comp Op).comp Un) A₁.action φ ψ (φ ≫ ψ) rfl]
      rfl
    · rw [TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_snd,
        TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_snd,
        Pseudofunctor.comp_mapComp'_eq_mapComp' Un A₂.action ((J.comp Op).map φ)
          ((J.comp Op).map ψ) ((J.comp Op).map (φ ≫ ψ)) h,
        Pseudofunctor.comp_mapComp'_eq_mapComp' ((J.comp Op).comp Un) A₂.action φ ψ (φ ≫ ψ) rfl]
      rfl
  have hact : act =
      Op.comp (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Un.whiskerLeft f) (Un.whiskerLeft g)) :=
    coherentActionTwoFibreProduct_eq Γ f g
  have hJU : (J.comp Op).comp Un = J := by
    have hext (P₁ Q₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete L)
        (h : P₁.toPrelaxFunctor = Q₁.toPrelaxFunctor) (hi : HEq P₁.mapId Q₁.mapId)
        (hc : HEq (@Pseudofunctor.mapComp _ _ _ _ P₁) (@Pseudofunctor.mapComp _ _ _ _ Q₁)) :
        P₁ = Q₁ := by
      cases P₁
      cases Q₁
      rw [@Pseudofunctor.mk.injEq]
      exact ⟨h, hi, hc⟩
    apply hext
    · have prelaxExt (P₁ Q₁ : PrelaxFunctor (LocallyDiscrete (Over S)ᵒᵖ) (LocallyDiscrete L))
          (h : P₁.toPrelaxFunctorStruct.toPrefunctor = Q₁.toPrelaxFunctorStruct.toPrefunctor) :
          P₁ = Q₁ := by
        cases P₁ with
        | mk ps pi pc =>
          cases Q₁ with
          | mk qs qi qc =>
            cases ps
            cases qs
            rw [@PrelaxFunctor.mk.injEq, @PrelaxFunctorStruct.mk.injEq]
            obtain rfl := h
            refine ⟨rfl, heq_of_eq ?_⟩
            funext a b φ ψ theta
            obtain rfl := LocallyDiscrete.eq_of_hom theta
            rw [Subsingleton.elim theta (𝟙 φ)]
            exact (pi φ).trans (qi φ).symm
      exact prelaxExt _ _ rfl
    · apply heq_of_eq
      funext a
      apply Iso.ext
      exact Subsingleton.elim _ _
    · apply heq_of_eq
      funext a0 b0 c0 φ ψ
      apply Iso.ext
      exact Subsingleton.elim _ _
  rw [hact]
  set X := TauCeti.Stack.twoFiberProduct.{u + 1, u} (Un.whiskerLeft f) (Un.whiskerLeft g)
  set lhs := J.comp (Op.comp X)
  set rhs := TauCeti.Stack.twoFiberProduct.{u + 1, u}
    (((J.comp Op).comp Un).whiskerLeft f) (((J.comp Op).comp Un).whiskerLeft g)
  have hComp {a b c : LocallyDiscrete (Over S)ᵒᵖ} (φ : a ⟶ b) (ψ : b ⟶ c) :
      lhs.mapComp φ ψ = rhs.mapComp φ ψ := by
    have hJ : J.map φ ≫ J.map ψ = J.map (φ ≫ ψ) :=
      (LocallyDiscrete.eq_of_hom (J.mapComp φ ψ).hom).symm
    rw [Pseudofunctor.comp_mapComp_eq_mapComp' J (Op.comp X) φ ψ]
    rw [Pseudofunctor.comp_mapComp'_eq_mapComp' Op X (J.map φ) (J.map ψ) (J.map (φ ≫ ψ)) hJ]
    dsimp only [Pseudofunctor.mapComp']
    rw [PrelaxFunctor.map₂Iso_eqToIso]
    have hroundC : Op.map (J.map φ) ≫ Op.map (J.map ψ) = Op.map (J.map (φ ≫ ψ)) :=
      (LocallyDiscrete.eq_of_hom (Op.mapComp (J.map φ) (J.map ψ)).hom).symm.trans
        (congrArg Op.map hJ)
    change X.mapComp' (Op.map (J.map φ)) (Op.map (J.map ψ)) (Op.map (J.map (φ ≫ ψ))) hroundC =
      rhs.mapComp φ ψ
    rw [← Pseudofunctor.mapComp'_eq_mapComp rhs φ ψ]
    exact hMapComp φ ψ hroundC
  have hlhs : lhs = rhs := by
    refine Stacks.CategoryTheory.Pseudofunctor.ext_of_locallyDiscrete lhs rhs (fun _ => rfl) ?_ ?_
    · intro a b φ
      have hm : lhs.map φ = rhs.map φ := by rfl
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hm
    · intro a b c φ ψ
      exact heq_of_eq (hComp φ ψ)
  rw [hlhs]
  show TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (((J.comp Op).comp Un).whiskerLeft f) (((J.comp Op).comp Un).whiskerLeft g) = _
  rw [hJU]

/-- The total space of the character line bundle over `X`, as a slice stack: the
2-fibre product of `X` and the character affine line over the equivariant point. -/
noncomputable def equivariantChowCharacterTotSpaceStack (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    FppfSliceStack S :=
  ⟨TauCeti.Stack.twoFiberProduct.{u + 1, u}
      ((yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft
        (equivariantChowToPoint X))
      ((yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft
        (equivariantChowToPoint (equivariantChowCharacterAffineLine (k := k) χ))),
    ⟨fun U => by
        have h1 : ∀ V : (Over S)ᵒᵖ, IsGroupoid
            (((yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor.comp
              X.action.action).obj ⟨V⟩) := by
          intro V
          rw [X.action.restrict]
          exact X.stack.property.1 V
        have h2 : ∀ V : (Over S)ᵒᵖ, IsGroupoid
            (((yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor.comp
              (equivariantChowCharacterAffineLine (k := k) χ).action.action).obj ⟨V⟩) := by
          intro V
          rw [(equivariantChowCharacterAffineLine (k := k) χ).action.restrict]
          exact (equivariantChowCharacterAffineLine (k := k) χ).stack.property.1 V
        have h3 : ∀ V : (Over S)ᵒᵖ, IsGroupoid
            (((yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor.comp
              (equivariantChowPoint (k := k) r).action.action).obj ⟨V⟩) := by
          intro V
          rw [(equivariantChowPoint (k := k) r).action.restrict]
          exact (equivariantChowPoint (k := k) r).stack.property.1 V
        have := h1 U
        have := h2 U
        have := h3 U
        infer_instance,
     by
        have hstackX : ((yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor.comp
            X.action.action).IsStack (Scheme.fppfTopology.over S) := by
          rw [X.action.restrict]
          exact X.stack.property.2
        have hstackA : ((yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor.comp
            (equivariantChowCharacterAffineLine (k := k) χ).action.action).IsStack
            (Scheme.fppfTopology.over S) := by
          rw [(equivariantChowCharacterAffineLine (k := k) χ).action.restrict]
          exact (equivariantChowCharacterAffineLine (k := k) χ).stack.property.2
        have hstackH : ((yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor.comp
            (equivariantChowPoint (k := k) r).action.action).IsStack
            (Scheme.fppfTopology.over S) := by
          rw [(equivariantChowPoint (k := k) r).action.restrict]
          exact (equivariantChowPoint (k := k) r).stack.property.2
        have := hstackX
        have := hstackA
        have := hstackH
        exact twoFibreProduct_isStack _ _ _⟩⟩

/-- The coherent torus action on the character total space slice stack over `X`. -/
noncomputable def equivariantChowCharacterTotSpaceAction (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    CoherentGroupPresheafAction (yonedaGrp.obj Tgrp)
      (equivariantChowCharacterTotSpaceStack X χ).val :=
  ⟨(coherentActionTwoFibreProductAction Tgrp
      (equivariantChowToPoint X)
      (equivariantChowToPoint (equivariantChowCharacterAffineLine (k := k) χ))).action,
    (coherentActionTwoFibreProductAction Tgrp
      (equivariantChowToPoint X)
      (equivariantChowToPoint (equivariantChowCharacterAffineLine (k := k) χ))).restrict.trans
        (singleObjSection_comp_coherentActionTwoFibreProduct_slice
          (equivariantChowToPoint X)
          (equivariantChowToPoint (equivariantChowCharacterAffineLine (k := k) χ)))⟩

/-- The underlying square of an action-diagram 2-fibre product of coherent group actions
is 2-Cartesian. -/
theorem coherentActionUnderlyingMap_twoFibreProduct_isTwoCartesian
    {B : Scheme.{u}} (G : Grp (Over B))
    {F₀ F₁ F₂ : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG₀ : ∀ U : (Over B)ᵒᵖ, IsGroupoid (F₀.obj ⟨U⟩))
    (hG₁ : ∀ U : (Over B)ᵒᵖ, IsGroupoid (F₁.obj ⟨U⟩))
    (hG₂ : ∀ U : (Over B)ᵒᵖ, IsGroupoid (F₂.obj ⟨U⟩))
    (hS₀ : F₀.IsStack (Scheme.fppfTopology.over B))
    (hS₁ : F₁.IsStack (Scheme.fppfTopology.over B))
    (hS₂ : F₂.IsStack (Scheme.fppfTopology.over B))
    (A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀)
    (A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁)
    (A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂)
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (hGL : ∀ U : (Over B)ᵒᵖ, IsGroupoid
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft g)).obj ⟨U⟩))
    (hSL : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft g)).IsStack
      (Scheme.fppfTopology.over B))
    (hL : (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
        (coherentActionTwoFibreProductAction G f g).action =
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft g)) :
    let X₀ : FppfSliceStack B := ⟨F₀, hG₀, hS₀⟩
    let X₁ : FppfSliceStack B := ⟨F₁, hG₁, hS₁⟩
    let X₂ : FppfSliceStack B := ⟨F₂, hG₂, hS₂⟩
    let Lval := TauCeti.Stack.twoFiberProduct.{u + 1, u}
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft g)
    let XL : FppfSliceStack B := ⟨Lval, hGL, hSL⟩
    let AL : CoherentGroupPresheafAction (yonedaGrp.obj G) XL.val :=
      ⟨(coherentActionTwoFibreProductAction G f g).action, hL⟩
    IsTwoCartesian
      (coherentActionUnderlyingMap G XL AL X₁ A₁
        (coherentActionTwoFibreProductFst G f g)).left
      (coherentActionUnderlyingMap G XL AL X₂ A₂
        (coherentActionTwoFibreProductSnd G f g)).left
      (coherentActionUnderlyingMap G X₁ A₁ X₀ A₀ f).left
      (coherentActionUnderlyingMap G X₂ A₂ X₀ A₀ g).left := by
  rcases A₀ with ⟨act₀, r₀⟩
  rcases A₁ with ⟨act₁, r₁⟩
  rcases A₂ with ⟨act₂, r₂⟩
  subst r₀
  subst r₁
  subst r₂
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  let α : J.comp act₁ ⟶ J.comp act₀ := J.whiskerLeft f
  let β : J.comp act₂ ⟶ J.comp act₀ := J.whiskerLeft g
  let Lval := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β
  let A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) (J.comp act₀) := ⟨act₀, rfl⟩
  let A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) (J.comp act₁) := ⟨act₁, rfl⟩
  let A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) (J.comp act₂) := ⟨act₂, rfl⟩
  let actL := (coherentActionTwoFibreProductAction G f g).action
  let hL' : J.comp actL = Lval := hL
  have hFst : (hL' ▸ J.whiskerLeft (coherentActionTwoFibreProductFst G f g) : Lval ⟶ J.comp act₁) =
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β :=
    singleObjSection_whiskerLeft_coherentActionTwoFibreProductFst_eq G f g hL
  have hSnd : (hL' ▸ J.whiskerLeft (coherentActionTwoFibreProductSnd G f g) : Lval ⟶ J.comp act₂) =
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β :=
    singleObjSection_whiskerLeft_coherentActionTwoFibreProductSnd_eq G f g hL
  let X₀ : FppfSliceStack B := ⟨J.comp act₀, hG₀, hS₀⟩
  let X₁ : FppfSliceStack B := ⟨J.comp act₁, hG₁, hS₁⟩
  let X₂ : FppfSliceStack B := ⟨J.comp act₂, hG₂, hS₂⟩
  let XL : FppfSliceStack B := ⟨Lval, hGL, hSL⟩
  let AL : CoherentGroupPresheafAction (yonedaGrp.obj G) XL.val := ⟨actL, hL'⟩
  change IsTwoCartesian
    (coherentActionUnderlyingMap G XL AL X₁ A₁
      (coherentActionTwoFibreProductFst G f g)).left
    (coherentActionUnderlyingMap G XL AL X₂ A₂
      (coherentActionTwoFibreProductSnd G f g)).left
    (coherentActionUnderlyingMap G X₁ A₁ X₀ A₀ f).left
    (coherentActionUnderlyingMap G X₂ A₂ X₀ A₀ g).left
  rw [coherentActionUnderlyingMap_eq, coherentActionUnderlyingMap_eq,
    coherentActionUnderlyingMap_eq, coherentActionUnderlyingMap_eq]
  change IsTwoCartesian
    (StackOver.ofSliceMap hGL hG₁ hSL hS₁
      (hL' ▸ J.whiskerLeft (coherentActionTwoFibreProductFst G f g) : Lval ⟶ J.comp act₁)).left
    (StackOver.ofSliceMap hGL hG₂ hSL hS₂
      (hL' ▸ J.whiskerLeft (coherentActionTwoFibreProductSnd G f g) : Lval ⟶ J.comp act₂)).left
    (StackOver.ofSliceMap hG₁ hG₀ hS₁ hS₀ α).left
    (StackOver.ofSliceMap hG₂ hG₀ hS₂ hS₀ β).left
  rw [hFst, hSnd]
  exact StackOver.ofSliceMap_twoFiberProduct_isTwoCartesian α β hG₁ hG₂ hG₀ hS₁ hS₂ hS₀ hGL hSL

/-- The character total space slice stack over `X` extends to a separated, finite-type
Deligne-Mumford stack over `Spec k`. -/
theorem equivariantChowCharacterTotSpace_isDM (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    IsSeparatedDMFiniteType
      (StackOver.ofSlice (equivariantChowCharacterTotSpaceStack X χ).val
        (equivariantChowCharacterTotSpaceStack X χ).property.1
        (equivariantChowCharacterTotSpaceStack X χ).property.2) := by
  let A1 := equivariantChowCharacterAffineLine (k := k) χ
  let Pt := equivariantChowPoint (k := k) r
  let Lstack := StackOver.ofSlice (equivariantChowCharacterTotSpaceStack X χ).val
    (equivariantChowCharacterTotSpaceStack X χ).property.1
    (equivariantChowCharacterTotSpaceStack X χ).property.2
  let toPtX := coherentActionUnderlyingMap Tgrp X.stack X.action Pt.stack Pt.action
    (equivariantChowToPoint X)
  let toPtA1 := coherentActionUnderlyingMap Tgrp A1.stack A1.action Pt.stack Pt.action
    (equivariantChowToPoint A1)
  let pUnder := coherentActionUnderlyingMap Tgrp (equivariantChowCharacterTotSpaceStack X χ)
    (equivariantChowCharacterTotSpaceAction X χ) X.stack X.action
    (coherentActionTwoFibreProductFst Tgrp (equivariantChowToPoint X)
      (equivariantChowToPoint A1))
  have hsq : IsTwoCartesian pUnder.left
      (coherentActionUnderlyingMap Tgrp (equivariantChowCharacterTotSpaceStack X χ)
        (equivariantChowCharacterTotSpaceAction X χ) A1.stack A1.action
        (coherentActionTwoFibreProductSnd Tgrp (equivariantChowToPoint X)
          (equivariantChowToPoint A1))).left
      toPtX.left toPtA1.left :=
    coherentActionUnderlyingMap_twoFibreProduct_isTwoCartesian Tgrp
      Pt.stack.property.1 X.stack.property.1 A1.stack.property.1
      Pt.stack.property.2 X.stack.property.2 A1.stack.property.2
      Pt.action X.action A1.action
      (equivariantChowToPoint X) (equivariantChowToPoint A1)
      (equivariantChowCharacterTotSpaceStack X χ).property.1
      (equivariantChowCharacterTotSpaceStack X χ).property.2
      (equivariantChowCharacterTotSpaceAction X χ).restrict
  obtain ⟨e, hequiv, -, ⟨j, hj⟩⟩ := exists_apex_equivalence_both_edges
    (stackTwoFibreProductCartesianCell_isTwoCartesian toPtX.left toPtA1.left) hsq
  let P := StackOver.twoFibreProduct toPtX toPtA1
  let eOver : StackOver.Hom P Lstack :=
    CategoryTheory.Over.homMk e (by
      apply strongTrans_eq_of_pt
      intro T x
      have h1 : Lstack.str ((e.app (.mk (op T))).toFunctor.obj x) =
          X.toStackOver.str (((e.vcomp pUnder.left).app (.mk (op T))).toFunctor.obj x) :=
        (pUnder.str_app T ((e.app (.mk (op T))).toFunctor.obj x)).symm
      have h2 : X.toStackOver.str (((e.vcomp pUnder.left).app (.mk (op T))).toFunctor.obj x) =
          X.toStackOver.str x.fst :=
        hom_eq (yoneda.obj S)
          ((X.toStackOver.toBase.app (.mk (op T))).toFunctor.map
            ((j.app (.mk (op T))).toNatTrans.app x))
      exact h1.trans h2)
  exact isSeparatedDMFiniteType_of_isFiberwiseEquiv eOver
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr (fun T => hequiv (op T)))
    (twoFibreProduct_dmFiniteType A1.isDM Pt.isDM X.isDM toPtA1 toPtX)

/-- The total space of the character line bundle over `X`, with the diagonal torus
action: `X × 𝔸¹_χ` as an equivariant Deligne-Mumford stack. -/
noncomputable def equivariantChowCharacterTotSpace (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    AffineEquivariantDMStack k r :=
  ⟨equivariantChowCharacterTotSpaceStack X χ,
    equivariantChowCharacterTotSpaceAction X χ,
    equivariantChowCharacterTotSpace_isDM X χ⟩

/-- The projection from the character total space to `X`, as an equivariant map. -/
noncomputable def equivariantChowCharacterTotSpaceProj (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    (equivariantChowCharacterTotSpace X χ).action.action ⟶ X.action.action :=
  coherentActionTwoFibreProductFst Tgrp (equivariantChowToPoint X)
    (equivariantChowToPoint (equivariantChowCharacterAffineLine (k := k) χ))

/-- The second projection from the character total space to the character affine line,
as an equivariant map. -/
noncomputable def equivariantChowCharacterTotSpaceSnd (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    (equivariantChowCharacterTotSpace X χ).action.action ⟶
      (equivariantChowCharacterAffineLine (k := k) χ).action.action :=
  coherentActionTwoFibreProductSnd Tgrp (equivariantChowToPoint X)
    (equivariantChowToPoint (equivariantChowCharacterAffineLine (k := k) χ))

/-- The action of the character total space is equivalent to the action-diagram 2-fibre
product of `X` and the character affine line over the point, compatibly with both
projections. -/
theorem equivariantChowCharacterTotSpace_action_equiv (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    let L := equivariantChowCharacterTotSpace X χ
    let A1 := equivariantChowCharacterAffineLine (k := k) χ
    ∃ α : L.action.action ⟶
        (coherentActionTwoFibreProductAction Tgrp
          (equivariantChowToPoint X) (equivariantChowToPoint A1)).action,
      (∀ x, (α.app x).toFunctor.IsEquivalence) ∧
      Nonempty (α ≫ coherentActionTwoFibreProductFst Tgrp
        (equivariantChowToPoint X) (equivariantChowToPoint A1) ≅
          equivariantChowCharacterTotSpaceProj X χ) ∧
      Nonempty (α ≫ coherentActionTwoFibreProductSnd Tgrp
        (equivariantChowToPoint X) (equivariantChowToPoint A1) ≅
          equivariantChowCharacterTotSpaceSnd X χ) :=
  ⟨Pseudofunctor.StrongTrans.id (equivariantChowCharacterTotSpace X χ).action.action, fun _ => by
      change (𝟭 _).IsEquivalence
      infer_instance,
    ⟨λ_ _⟩, ⟨λ_ _⟩⟩

/-- The underlying square of the character total space over `X` and the character affine
line over the equivariant point is 2-Cartesian. -/
theorem equivariantChowCharacterTotSpace_underlying_isTwoCartesian
    (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    let L := equivariantChowCharacterTotSpace X χ
    let A1 := equivariantChowCharacterAffineLine (k := k) χ
    let Pt := equivariantChowPoint (k := k) r
    IsTwoCartesian
      (coherentActionUnderlyingMap Tgrp L.stack L.action X.stack X.action
        (equivariantChowCharacterTotSpaceProj X χ)).left
      (coherentActionUnderlyingMap Tgrp L.stack L.action A1.stack A1.action
        (equivariantChowCharacterTotSpaceSnd X χ)).left
      (coherentActionUnderlyingMap Tgrp X.stack X.action Pt.stack Pt.action
        (equivariantChowToPoint X)).left
      (coherentActionUnderlyingMap Tgrp A1.stack A1.action Pt.stack Pt.action
        (equivariantChowToPoint A1)).left :=
  coherentActionUnderlyingMap_twoFibreProduct_isTwoCartesian Tgrp
    (equivariantChowPoint (k := k) r).stack.property.1
    X.stack.property.1
    (equivariantChowCharacterAffineLine (k := k) χ).stack.property.1
    (equivariantChowPoint (k := k) r).stack.property.2
    X.stack.property.2
    (equivariantChowCharacterAffineLine (k := k) χ).stack.property.2
    (equivariantChowPoint (k := k) r).action
    X.action
    (equivariantChowCharacterAffineLine (k := k) χ).action
    (equivariantChowToPoint X)
    (equivariantChowToPoint (equivariantChowCharacterAffineLine (k := k) χ))
    (equivariantChowCharacterTotSpaceStack X χ).property.1
    (equivariantChowCharacterTotSpaceStack X χ).property.2
    (equivariantChowCharacterTotSpaceAction X χ).restrict

/-- The zero section of the character total space over `X` exists as an equivariant map
whose composite with the projection is isomorphic to the identity. -/
theorem equivariantChowCharacterTotSpace_zero_exists (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    ∃ s : X.action.action ⟶ (equivariantChowCharacterTotSpace X χ).action.action,
      Nonempty (s ≫ equivariantChowCharacterTotSpaceProj X χ ≅ 𝟙 X.action.action) := by
  obtain ⟨z, hz⟩ := equivariantChowCharacterAffineLine_zero_exists (k := k) χ
  let A1 := equivariantChowCharacterAffineLine (k := k) χ
  let uInv : X.action.action ⟶ (DoubleOp).comp ((DoubleUnop).comp X.action.action) :=
    { app := fun _ => CategoryStruct.id _
      naturality := fun _ => Iso.refl _
      naturality_naturality := fun {a b} f g hη => by
        obtain rfl := LocallyDiscrete.eq_of_hom hη
        obtain rfl := Subsingleton.elim hη (𝟙 _)
        simp only [PrelaxFunctor.map₂_id]
        exact Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id _ _ _ _ _
      naturality_id := fun a => by
        ext y
        change 𝟙 _ ≫ ((((DoubleOp).comp ((DoubleUnop).comp X.action.action)).mapId
            a).hom.toNatTrans.app y) =
          (X.action.action.mapId a).hom.toNatTrans.app y ≫ 𝟙 _ ≫ 𝟙 _
        rw [← Pseudofunctor.mapId'_eq_mapId X.action.action,
          ← Pseudofunctor.mapId'_eq_mapId ((DoubleOp).comp ((DoubleUnop).comp X.action.action))]
        simp only [Pseudofunctor.comp_mapId'_eq_mapId']
        erw [Category.id_comp, Category.comp_id, Category.comp_id]
        rfl
      naturality_comp := fun f g => by
        ext y
        change 𝟙 _ ≫ ((((DoubleOp).comp ((DoubleUnop).comp X.action.action)).mapComp
            f g).hom.toNatTrans.app y) =
          (X.action.action.mapComp f g).hom.toNatTrans.app y ≫
            𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (((DoubleOp).comp ((DoubleUnop).comp X.action.action)).map
              g).toFunctor.map (𝟙 _) ≫ 𝟙 _
        rw [← Pseudofunctor.mapComp'_eq_mapComp X.action.action,
          ← Pseudofunctor.mapComp'_eq_mapComp ((DoubleOp).comp ((DoubleUnop).comp X.action.action))]
        simp only [Pseudofunctor.comp_mapComp'_eq_mapComp']
        erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
          Category.comp_id, Category.comp_id, Category.comp_id, Category.comp_id]
        rfl }
  have hinner : (equivariantChowToPoint X ≫ z) ≫ equivariantChowToPoint A1 ≅
      equivariantChowToPoint X :=
    Bicategory.associator (B := LocallyDiscrete Labels ⥤ᵖ Cat.{u, u + 1})
        (equivariantChowToPoint X) z (equivariantChowToPoint A1) ≪≫
      Bicategory.whiskerLeftIso (B := LocallyDiscrete Labels ⥤ᵖ Cat.{u, u + 1})
        (equivariantChowToPoint X) hz.some ≪≫
      Bicategory.rightUnitor (B := LocallyDiscrete Labels ⥤ᵖ Cat.{u, u + 1})
        (equivariantChowToPoint X)
  have hwiso : (DoubleUnop).whiskerLeft (equivariantChowToPoint X) ≅
      (DoubleUnop).whiskerLeft ((equivariantChowToPoint X ≫ z) ≫ equivariantChowToPoint A1) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun a => Iso.mk (hinner.symm.hom.as.app ((DoubleUnop).obj a))
        (hinner.symm.inv.as.app ((DoubleUnop).obj a))
        (congrArg (fun m => m.as.app ((DoubleUnop).obj a)) hinner.symm.hom_inv_id)
        (congrArg (fun m => m.as.app ((DoubleUnop).obj a)) hinner.symm.inv_hom_id))
      (fun f => hinner.symm.hom.as.naturality ((DoubleUnop).map f))
  have he : Pseudofunctor.StrongTrans.id ((DoubleUnop).comp X.action.action) ≫
        (DoubleUnop).whiskerLeft (equivariantChowToPoint X) ≅
      (DoubleUnop).whiskerLeft (equivariantChowToPoint X ≫ z) ≫
        (DoubleUnop).whiskerLeft (equivariantChowToPoint A1) :=
    Bicategory.leftUnitor (B := LocallyDiscrete Labelsᵒᵖᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _ ≪≫
      hwiso ≪≫ Pseudofunctor.whiskerLeftComp (DoubleUnop) _ _
  let s0 := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    ((DoubleUnop).whiskerLeft (equivariantChowToPoint X))
    ((DoubleUnop).whiskerLeft (equivariantChowToPoint A1))
    (Pseudofunctor.StrongTrans.id ((DoubleUnop).comp X.action.action))
    ((DoubleUnop).whiskerLeft (equivariantChowToPoint X ≫ z))
    he
  let hLift := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u}
    ((DoubleUnop).whiskerLeft (equivariantChowToPoint X))
    ((DoubleUnop).whiskerLeft (equivariantChowToPoint A1))
    (Pseudofunctor.StrongTrans.id ((DoubleUnop).comp X.action.action))
    ((DoubleUnop).whiskerLeft (equivariantChowToPoint X ≫ z))
    he
  have hGen : ∀ (P : LocallyDiscrete Labels ⥤ᵖ Cat.{u, u + 1})
      (hP : P = coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp)
        (equivariantChowToPoint X) (equivariantChowToPoint A1))
      (p : P ⟶ X.action.action)
      (du : Pseudofunctor.StrongTrans ((DoubleOp).comp ((DoubleUnop).comp X.action.action))
        X.action.action)
      (hdu_app : ∀ a, du.app a = CategoryStruct.id _)
      (hdu_nat : ∀ {a b} (u : a ⟶ b), HEq (du.naturality u) (Iso.refl (X.action.action.map u)))
      (hp : HEq p ((DoubleOp).whiskerLeft (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((DoubleUnop).whiskerLeft (equivariantChowToPoint X))
        ((DoubleUnop).whiskerLeft (equivariantChowToPoint A1))) ≫ du)),
      ∃ s : X.action.action ⟶ P, Nonempty (s ≫ p ≅ 𝟙 X.action.action) := by
    intro P hP p du hdu_app hdu_nat hp
    subst hP
    obtain rfl := eq_of_heq hp
    cases du with
    | mk du_app du_nat du_nn du_ni du_nc =>
      have hda : du_app = fun _ => CategoryStruct.id _ := funext hdu_app
      subst hda
      have hdn : ∀ {a b} (u : a ⟶ b), du_nat u = Iso.refl (X.action.action.map u) :=
        fun u => eq_of_heq (hdu_nat u)
      let du0 : (DoubleOp).comp ((DoubleUnop).comp X.action.action) ⟶ X.action.action :=
        ⟨fun _ => CategoryStruct.id _, du_nat, du_nn, du_ni, du_nc⟩
      let fst0 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((DoubleUnop).whiskerLeft (equivariantChowToPoint X))
        ((DoubleUnop).whiskerLeft (equivariantChowToPoint A1))
      let s : X.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp)
          (equivariantChowToPoint X) (equivariantChowToPoint A1) :=
        uInv ≫ (DoubleOp).whiskerLeft s0
      let isoMid : (DoubleOp).whiskerLeft s0 ≫ (DoubleOp).whiskerLeft fst0 ≅
          𝟙 ((DoubleOp).comp ((DoubleUnop).comp X.action.action)) :=
        (Pseudofunctor.whiskerLeftComp (DoubleOp) s0 fst0).symm ≪≫
          (show (DoubleOp).whiskerLeft (s0 ≫ fst0) ≅
              (DoubleOp).whiskerLeft (𝟙 ((DoubleUnop).comp X.action.action)) from
            Pseudofunctor.StrongTrans.isoMk
              (fun a => Iso.mk (hLift.hom.as.app ((DoubleOp).obj a))
                (hLift.inv.as.app ((DoubleOp).obj a))
                (congrArg (fun m => m.as.app ((DoubleOp).obj a)) hLift.hom_inv_id)
                (congrArg (fun m => m.as.app ((DoubleOp).obj a)) hLift.inv_hom_id))
              (fun f => hLift.hom.as.naturality ((DoubleOp).map f))) ≪≫
          Pseudofunctor.whiskerLeftId (DoubleOp) ((DoubleUnop).comp X.action.action)
      let isoUD : uInv ≫ du0 ≅ 𝟙 X.action.action :=
        Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (fun {a b} f => by
          apply Cat.Hom₂.ext
          ext x
          change 𝟙 _ ≫ ((Pseudofunctor.StrongTrans.id X.action.action).naturality f).hom.toNatTrans.app x =
            ((uInv ≫ du0).naturality f).hom.toNatTrans.app x ≫
              (X.action.action.map f).toFunctor.map (𝟙 x)
          rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app uInv du0 f x,
            CategoryTheory.Functor.map_id]
          erw [Pseudofunctor.StrongTrans.id_naturality_hom_app]
          change 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ (du_nat f).hom.toNatTrans.app _) ≫ 𝟙 _
          rw [hdn f]
          simp only [Iso.refl_hom, Cat.Hom₂.id_app, Category.comp_id]
          exact (Category.comp_id _).symm)
      refine ⟨s, ⟨(α_ uInv ((DoubleOp).whiskerLeft s0) ((DoubleOp).whiskerLeft fst0 ≫ du0)) ≪≫
        Bicategory.whiskerLeftIso uInv
          ((α_ ((DoubleOp).whiskerLeft s0) ((DoubleOp).whiskerLeft fst0) du0).symm ≪≫
            Bicategory.whiskerRightIso isoMid du0 ≪≫ λ_ du0) ≪≫
        isoUD⟩⟩
  exact hGen (equivariantChowCharacterTotSpace X χ).action.action
    (coherentActionTwoFibreProductAction_action Tgrp (equivariantChowToPoint X)
      (equivariantChowToPoint A1))
    (equivariantChowCharacterTotSpaceProj X χ)
    (coherentActionDoubleUnitor Tgrp X.action)
    (coherentActionDoubleUnitor_app Tgrp X.action)
    (fun u => coherentActionDoubleUnitor_naturality_heq Tgrp X.action u)
    (coherentActionTwoFibreProductFst_heq Tgrp (equivariantChowToPoint X)
      (equivariantChowToPoint A1))

/-- The zero section of the character total space over `X`. -/
noncomputable def equivariantChowCharacterTotSpaceZero (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    X.action.action ⟶ (equivariantChowCharacterTotSpace X χ).action.action :=
  Classical.choose (equivariantChowCharacterTotSpace_zero_exists X χ)

/-- The underlying slice stack of the character affine line is the represented slice
stack of `𝔸¹_S`. -/
theorem equivariantChowCharacterAffineLine_stack_val
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    (equivariantChowCharacterAffineLine (k := k) χ).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj (Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S))) := by
  let A1 := equivariantChowCharacterAffineLine (k := k) χ
  let A1Sch : Over S := Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S)
  let : ModObj (Tgrp).X A1Sch :=
    characterAct ((splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm) χ
  have hact := equivariantChowCharacterAffineLine_action_action (k := k) χ
  have hcomp1 : ∀ {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
      (φ : C ⥤ D) (K : D ⥤ Cat.{u, u + 1}),
      φ.toPseudofunctor.comp K.toPseudofunctor' = (φ ⋙ K).toPseudofunctor' := by
    intro C _ D _ φ K
    rw [← CategoryTheory.Functor.toPseudofunctor_comp_id_eq_toPseudofunctor' K,
      ← CategoryTheory.Functor.toPseudofunctor_comp_id_eq_toPseudofunctor' (φ ⋙ K)]
    have hext (P Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
        (h : P.toPrelaxFunctor = Q.toPrelaxFunctor) (hi : HEq P.mapId Q.mapId)
        (hc : HEq (@Pseudofunctor.mapComp _ _ _ _ P) (@Pseudofunctor.mapComp _ _ _ _ Q)) :
        P = Q := by
      cases P
      cases Q
      rw [@Pseudofunctor.mk.injEq]
      exact ⟨h, hi, hc⟩
    apply hext
    · have prelaxExt (P Q : PrelaxFunctor (LocallyDiscrete C) Cat.{u, u + 1})
          (h : P.toPrelaxFunctorStruct.toPrefunctor = Q.toPrelaxFunctorStruct.toPrefunctor) :
          P = Q := by
        cases P with
        | mk ps pi pc =>
          cases Q with
          | mk qs qi qc =>
            cases ps
            cases qs
            rw [@PrelaxFunctor.mk.injEq, @PrelaxFunctorStruct.mk.injEq]
            obtain rfl := h
            refine ⟨rfl, heq_of_eq ?_⟩
            funext a b x y w
            obtain rfl := LocallyDiscrete.eq_of_hom w
            rw [Subsingleton.elim w (CategoryStruct.id x)]
            exact (pi x).trans (qi x).symm
      exact prelaxExt _ _ rfl
    · apply heq_of_eq
      funext a
      exact (CategoryTheory.Pseudofunctor.toPseudofunctor_comp_comp_mapId φ K
        (𝟭 Cat.{u, u + 1}).toPseudofunctor' a).symm
    · apply heq_of_eq
      funext a b c x y
      exact (CategoryTheory.Pseudofunctor.toPseudofunctor_comp_comp_mapComp φ K
        (𝟭 Cat.{u, u + 1}).toPseudofunctor' x y).symm
  have hcomp2 : (yonedaGrp.obj Tgrp).singleObjSection.toFunctor ⋙
      schemeActionPoints Tgrp A1Sch = yoneda.obj A1Sch := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun U V f => ?_)
    apply ConcreteCategory.hom_ext
    intro q
    change (show V.unop ⟶ (Tgrp).X from
      ((yonedaGrp.obj Tgrp).singleObjSection.toFunctor.map f).fiber) • (f.unop ≫ q) =
        f.unop ≫ q
    have hf : (show V.unop ⟶ (Tgrp).X from
      ((yonedaGrp.obj Tgrp).singleObjSection.toFunctor.map f).fiber) = 1 := rfl
    rw [hf, one_smul]
  have hcomp3 : (yoneda.obj A1Sch) ⋙ discreteCat.{u, u + 1} =
      Pseudofunctor.ofPresheafFunctor.{u + 1} (yoneda.obj A1Sch) := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y f => ?_)
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun a b h => ?_)
    exact (@IsDiscrete.subsingleton (ULift.{u + 1} (Discrete (Y.unop ⟶ A1Sch))) _
      (CategoryTheory.isDiscrete_ulift _) _ _).elim _ _
  rw [← A1.action.restrict, hact, hcomp1, ← CategoryTheory.Functor.assoc, hcomp2, hcomp3]
  rfl

/-- Any two morphisms over `B` into a stack over `B` equivalent to the base scheme `B`
are 2-isomorphic. -/
theorem stackOver_iso_of_target_equiv_base {B : Scheme.{u}}
    {Y Pt : StackOver B}
    (ePt : StackOver.Hom ⟨schemeStack B, schemeStackMap (𝟙 B)⟩ Pt)
    (hePt : ePt.left.IsFiberwiseEquiv)
    (f g : StackOver.Hom Y Pt) :
    Nonempty ((show Y.X.toSchPseudofunctor ⟶ Pt.X.toSchPseudofunctor from f.left) ≅
      (show Y.X.toSchPseudofunctor ⟶ Pt.X.toSchPseudofunctor from g.left)) := by
  let PtOver : StackOver B := ⟨schemeStack B, schemeStackMap (𝟙 B)⟩
  have : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (ePt.left.app a).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff ePt.left).mp hePt T
  let Ept := ePt.left.equivalenceOfIsEquivalence
  have hEq : (show Y.X.toSchPseudofunctor ⟶ Pt.X.toSchPseudofunctor from f.left) ≫ Ept.inv =
      (show Y.X.toSchPseudofunctor ⟶ Pt.X.toSchPseudofunctor from g.left) ≫ Ept.inv := by
    apply strongTrans_eq_of_pt
    intro T x
    have hEptStr : ∀ z : Pt.X.toSchPseudofunctor.obj (.mk (op T)),
        pt (yoneda.obj B) ((Ept.inv.app (.mk (op T))).toFunctor.obj z) = Pt.str z := by
      intro z
      have h1 : Pt.str ((Ept.hom.app (.mk (op T))).toFunctor.obj
            ((Ept.inv.app (.mk (op T))).toFunctor.obj z)) =
          PtOver.str ((Ept.inv.app (.mk (op T))).toFunctor.obj z) :=
        ePt.str_app T ((Ept.inv.app (.mk (op T))).toFunctor.obj z)
      have h2 : PtOver.str ((Ept.inv.app (.mk (op T))).toFunctor.obj z) =
          pt (yoneda.obj B) ((Ept.inv.app (.mk (op T))).toFunctor.obj z) := by
        change ((Ept.inv.app (.mk (op T))).toFunctor.obj z).down.as ≫ 𝟙 B = _
        exact Category.comp_id _
      have h3 : Pt.str ((Ept.hom.app (.mk (op T))).toFunctor.obj
            ((Ept.inv.app (.mk (op T))).toFunctor.obj z)) = Pt.str z :=
        hom_eq (yoneda.obj B)
          ((Pt.toBase.app (.mk (op T))).toFunctor.map
            ((Ept.counit.hom.as.app (.mk (op T))).toNatTrans.app z))
      exact h2.symm.trans (h1.symm.trans h3)
    exact ((hEptStr _).trans (f.str_app T x)).trans ((hEptStr _).trans (g.str_app T x)).symm
  exact ⟨(ρ_ (show Y.X.toSchPseudofunctor ⟶ Pt.X.toSchPseudofunctor from f.left)).symm ≪≫
    Bicategory.whiskerLeftIso _ Ept.counit.symm ≪≫
    (α_ _ _ _).symm ≪≫
    eqToIso (congrArg (· ≫ Ept.hom) hEq) ≪≫
    α_ _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ Ept.counit ≪≫
    ρ_ (show Y.X.toSchPseudofunctor ⟶ Pt.X.toSchPseudofunctor from g.left)⟩

/-- A separated morphism of schemes induces a representable separated morphism of scheme
stacks. -/
theorem schemeStackMap_isRepresentableWith_isSeparatedHom {X Y : Scheme.{u}}
    (q : X ⟶ Y) [IsSeparated q] :
    IsRepresentableWith IsSeparatedHom (schemeStackMap q) := by
  refine ⟨(schemeStack X).isGroupoid, (schemeStack Y).isGroupoid, fun T t => ?_⟩
  let g : T ⟶ Y := yoneda.preimage (homOfStrongTrans t)
  have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
  have hr_hom : homOfStrongTrans (schemeStackMap q) = yoneda.map q := by
    ext b x
    rfl
  have hpb : IsPullback (yoneda.map (Limits.pullback.fst q g))
      (yoneda.map (Limits.pullback.snd q g))
      (homOfStrongTrans (schemeStackMap q)) (homOfStrongTrans t) := by
    rw [hr_hom, ← hg]
    exact (IsPullback.of_hasPullback q g).map yoneda
  obtain ⟨R, heR, htoBase⟩ := exists_spaceRep_toBase_eq
    (X := AlgSpace.ofScheme.obj X) (Y := AlgSpace.ofScheme.obj Y)
    (m := schemeStackMap q) (t := t)
    (IsAlgebraicSpace.yoneda_obj (Limits.pullback q g)) hpb
  refine ⟨R, isSeparatedHom_of_presheaf_isSeparated R.toBase ?_⟩
  have hSepSnd : IsSeparated (Limits.pullback.snd q g) := inferInstance
  let Psep := MorphismProperty.presheaf (@AlgebraicGeometry.IsSeparated.{u} : MorphismProperty Scheme.{u})
  have hys : Psep (yoneda.map (Limits.pullback.snd q g)) :=
    (CategoryTheory.MorphismProperty.relative_map_iff (F := yoneda)
      (P := (@AlgebraicGeometry.IsSeparated.{u} : MorphismProperty Scheme.{u}))).mpr hSepSnd
  have : Psep.RespectsIso :=
    MorphismProperty.relative_respectsIso
      (P := (@AlgebraicGeometry.IsSeparated.{u} : MorphismProperty Scheme.{u})) (F := yoneda)
  let i : Arrow.mk R.toBase ≅ Arrow.mk (yoneda.map (Limits.pullback.snd q g)) :=
    Arrow.isoMk (eqToIso heR) (Iso.refl (yoneda.obj T)) (by simpa using htoBase.symm)
  exact (MorphismProperty.arrow_mk_iso_iff Psep i).mpr hys

/-- If two equivariant maps of coherent group actions compose to an isomorphism with the
identity, then their underlying stack morphisms compose to an isomorphism with the
identity. -/
theorem coherentActionUnderlyingMap_comp_id_iso {B : Scheme.{u}} (G : Grp (Over B))
    {F₁ F₂ : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG₁ : ∀ U : (Over B)ᵒᵖ, IsGroupoid (F₁.obj ⟨U⟩))
    (hG₂ : ∀ U : (Over B)ᵒᵖ, IsGroupoid (F₂.obj ⟨U⟩))
    (hS₁ : F₁.IsStack (Scheme.fppfTopology.over B))
    (hS₂ : F₂.IsStack (Scheme.fppfTopology.over B))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂)
    (f : A.action ⟶ D.action) (g : D.action ⟶ A.action)
    (hfg : f ≫ g ≅ 𝟙 A.action) :
    Nonempty ((show (StackOver.ofSlice F₁ hG₁ hS₁).X.toSchPseudofunctor ⟶
          (StackOver.ofSlice F₁ hG₁ hS₁).X.toSchPseudofunctor from
        Pseudofunctor.StrongTrans.vcomp
          (coherentActionUnderlyingMap G ⟨F₁, hG₁, hS₁⟩ A ⟨F₂, hG₂, hS₂⟩ D f).left
          (coherentActionUnderlyingMap G ⟨F₂, hG₂, hS₂⟩ D ⟨F₁, hG₁, hS₁⟩ A g).left) ≅
      Pseudofunctor.StrongTrans.id (StackOver.ofSlice F₁ hG₁ hS₁).X.toSchPseudofunctor) := by
  rcases A with ⟨actA, rA⟩
  rcases D with ⟨actD, rD⟩
  subst rA
  subst rD
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  let X₁ : FppfSliceStack B := ⟨J.comp actA, hG₁, hS₁⟩
  let X₂ : FppfSliceStack B := ⟨J.comp actD, hG₂, hS₂⟩
  let A' : CoherentGroupPresheafAction (yonedaGrp.obj G) X₁.val := ⟨actA, rfl⟩
  let D' : CoherentGroupPresheafAction (yonedaGrp.obj G) X₂.val := ⟨actD, rfl⟩
  change Nonempty ((show (StackOver.ofSlice X₁.val X₁.property.1 X₁.property.2).X.toSchPseudofunctor ⟶
        (StackOver.ofSlice X₁.val X₁.property.1 X₁.property.2).X.toSchPseudofunctor from
      Pseudofunctor.StrongTrans.vcomp
        (coherentActionUnderlyingMap G X₁ A' X₂ D' f).left
        (coherentActionUnderlyingMap G X₂ D' X₁ A' g).left) ≅
    Pseudofunctor.StrongTrans.id
      (StackOver.ofSlice X₁.val X₁.property.1 X₁.property.2).X.toSchPseudofunctor)
  rw [coherentActionUnderlyingMap_eq, coherentActionUnderlyingMap_eq]
  dsimp only
  let i1 := StackOver.ofSliceMapComp hG₁ hG₂ hG₁ hS₁ hS₂ hS₁
    (J.whiskerLeft f) (J.whiskerLeft g) (J.whiskerLeft f ≫ J.whiskerLeft g)
    (Pseudofunctor.CoGrothendieck.mapCompIso (J.whiskerLeft f) (J.whiskerLeft g)).symm
    (fun _ => rfl)
  have iW : J.whiskerLeft f ≫ J.whiskerLeft g ≅ Pseudofunctor.StrongTrans.id (J.comp actA) :=
    (Pseudofunctor.whiskerLeftComp J f g).symm ≪≫
      (show J.whiskerLeft (f ≫ g) ≅ J.whiskerLeft (𝟙 actA) from
        Pseudofunctor.StrongTrans.isoMk
          (fun a => Iso.mk (hfg.hom.as.app (J.obj a)) (hfg.inv.as.app (J.obj a))
            (congrArg (fun m => m.as.app (J.obj a)) hfg.hom_inv_id)
            (congrArg (fun m => m.as.app (J.obj a)) hfg.inv_hom_id))
          (fun u => hfg.hom.as.naturality (J.map u))) ≪≫
      Pseudofunctor.whiskerLeftId J actA
  obtain ⟨i2⟩ := StackOver.ofSliceMap_iso_of_iso hG₁ hG₁ hS₁ hS₁ iW
  obtain ⟨i3⟩ := StackOver.ofSliceMap_id_iso hG₁ hS₁
  exact ⟨i1 ≪≫ i2 ≪≫ i3⟩

/-- The projection from the character total space is flat of pure relative dimension 1,
the zero section is proper, and the projection after the zero section is isomorphic to
the identity. -/
theorem equivariantChowCharacterTotSpace_maps_properties (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    let L := equivariantChowCharacterTotSpace X χ
    let p := equivariantChowCharacterTotSpaceProj X χ
    let s := equivariantChowCharacterTotSpaceZero X χ
    IsFlatMorphismDMStacks
        (coherentActionUnderlyingMap Tgrp L.stack L.action X.stack X.action p).left ∧
      IsPureRelativeDimensionDMStacks
        (coherentActionUnderlyingMap Tgrp L.stack L.action X.stack X.action p).left 1 ∧
      IsProperMorphismDMStacks X.isDM L.isDM
        (coherentActionUnderlyingMap Tgrp X.stack X.action L.stack L.action s) ∧
      Nonempty (s ≫ p ≅ 𝟙 X.action.action) := by
  let L := equivariantChowCharacterTotSpace X χ
  let p := equivariantChowCharacterTotSpaceProj X χ
  let s := equivariantChowCharacterTotSpaceZero X χ
  let A1 := equivariantChowCharacterAffineLine (k := k) χ
  let Pt := equivariantChowPoint (k := k) r
  let A1Sch : Over S := Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S)
  let PtSch : Over S := Over.mk (𝟙 S)
  let toPtX := coherentActionUnderlyingMap Tgrp X.stack X.action Pt.stack Pt.action
    (equivariantChowToPoint X)
  let toPtA1 := coherentActionUnderlyingMap Tgrp A1.stack A1.action Pt.stack Pt.action
    (equivariantChowToPoint A1)
  let pUnder := coherentActionUnderlyingMap Tgrp L.stack L.action X.stack X.action p
  let sUnder := coherentActionUnderlyingMap Tgrp X.stack X.action L.stack L.action s
  have hsp : Nonempty (s ≫ p ≅ 𝟙 X.action.action) :=
    Classical.choose_spec (equivariantChowCharacterTotSpace_zero_exists X χ)
  let A1Over : StackOver S := ⟨schemeStack A1Sch.left, schemeStackMap A1Sch.hom⟩
  let PtOver : StackOver S := ⟨schemeStack S, schemeStackMap (𝟙 S)⟩
  let πA1 : StackOver.Hom A1Over PtOver :=
    CategoryTheory.Over.homMk (schemeStackMap A1Sch.hom) (by
      apply strongTrans_eq_of_pt
      intro T x
      change (x.down.as ≫ A1Sch.hom) ≫ 𝟙 S = x.down.as ≫ A1Sch.hom
      exact Category.comp_id _)
  obtain ⟨eA1, heA1⟩ :=
    ofSlice_ofPresheaf_equiv_schemeStack A1Sch A1.stack.property.1 A1.stack.property.2
      (equivariantChowCharacterAffineLine_stack_val (k := k) χ)
  obtain ⟨ePt, hePt⟩ :=
    ofSlice_ofPresheaf_equiv_schemeStack PtSch Pt.stack.property.1 Pt.stack.property.2
      (Classical.choose_spec (equivariantChowPoint_exists (k := k) r)).1
  let eA1_toPt : StackOver.Hom A1Over Pt.toStackOver :=
    CategoryStruct.comp (X := A1Over.toOver) (Y := A1.toStackOver.toOver)
      (Z := Pt.toStackOver.toOver) eA1 toPtA1
  let πA1_ePt : StackOver.Hom A1Over Pt.toStackOver :=
    CategoryStruct.comp (X := A1Over.toOver) (Y := PtOver.toOver)
      (Z := Pt.toStackOver.toOver) πA1 ePt
  obtain ⟨isoSq⟩ := stackOver_iso_of_target_equiv_base ePt hePt eA1_toPt πA1_ePt
  have hSmoothDim : SmoothOfRelativeDimension 1 A1Sch.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (AffineSpace (ULift (Fin 1)) S ↘ S))
  have hSP := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension A1Sch.hom).mp hSmoothDim
  have : Smooth A1Sch.hom := hSP.1
  have : PureRelativeDimension 1 A1Sch.hom := hSP.2
  have : Flat A1Sch.hom := inferInstance
  have : LocallyOfFiniteType A1Sch.hom := inferInstance
  have : QuasiCompact A1Sch.hom := inferInstance
  have : IsSeparated A1Sch.hom := inferInstance
  have : IsSeparated PtSch.hom := inferInstanceAs (IsSeparated (𝟙 S))
  have : LocallyOfFiniteType PtSch.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  have : QuasiCompact PtSch.hom := inferInstanceAs (QuasiCompact (𝟙 S))
  have hπFlat : IsFlatMorphismDMStacks πA1.left := schemeStackMap_isFlatMorphismDMStacks
  have hπDim : IsPureRelativeDimensionDMStacks πA1.left 1 :=
    schemeStackMap_isPureRelativeDimensionDMStacks
  have hA1OverDM : IsSeparatedDMFiniteType A1Over := schemeStackOver_dm_ft A1Sch
  have hPtOverDM : IsSeparatedDMFiniteType PtOver := schemeStackOver_dm_ft PtSch
  have htoPtA1FP : IsFlatMorphismDMStacks toPtA1.left ∧
      IsPureRelativeDimensionDMStacks toPtA1.left 1 :=
    (flat_pure_of_equiv toPtA1 πA1 eA1.left heA1 ePt hePt isoSq.hom.as
      (fun U => by
        change IsIso (isoSq.hom.as.app U)
        exact ⟨isoSq.inv.as.app U,
          congrArg (fun m => m.as.app U) isoSq.hom_inv_id,
          congrArg (fun m => m.as.app U) isoSq.inv_hom_id⟩)
      hA1OverDM hPtOverDM).2.2 1 hπFlat hπDim
  have hFstFP := twoFibreProductFst_flat_pureDimension_of_isTwoCartesian
    Pt.isDM A1.isDM X.isDM toPtA1 toPtX htoPtA1FP.1 1 htoPtA1FP.2
  have hCart := equivariantChowCharacterTotSpace_underlying_isTwoCartesian X χ
  obtain ⟨e, hequiv, -, ⟨j, hj⟩⟩ := exists_apex_equivalence_both_edges
    (stackTwoFibreProductCartesianCell_isTwoCartesian toPtX.left toPtA1.left) hCart
  have hpFP : IsFlatMorphismDMStacks pUnder.left ∧
      IsPureRelativeDimensionDMStacks pUnder.left 1 := by
    let P := StackOver.twoFibreProduct toPtX toPtA1
    have hPDM : IsSeparatedDMFiniteType P :=
      twoFibreProduct_dmFiniteType A1.isDM Pt.isDM X.isDM toPtA1 toPtX
    let fstOver := StackOver.twoFibreProductFst toPtX toPtA1
    let idX : StackOver.Hom X.toStackOver X.toStackOver := 𝟙 X.toStackOver.toOver
    have hidEquiv : idX.left.IsFiberwiseEquiv :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff idX.left).mpr (fun _ => by
        change (𝟭 _).IsEquivalence
        infer_instance)
    let jIso : (show P.X.toSchPseudofunctor ⟶ X.toStackOver.X.toSchPseudofunctor from
        e.vcomp pUnder.left) ≅
        (show P.X.toSchPseudofunctor ⟶ X.toStackOver.X.toSchPseudofunctor from fstOver.left) :=
      Pseudofunctor.StrongTrans.isoMk
        (fun a => @asIso _ _ _ _ (j.app a) (hj a))
        (fun f => j.naturality f)
    let mod1 : Pseudofunctor.StrongTrans.Modification (e.vcomp pUnder.left)
        (fstOver.left.vcomp idX.left) :=
      (jIso ≪≫ (ρ_ (show P.X.toSchPseudofunctor ⟶ X.toStackOver.X.toSchPseudofunctor from
        fstOver.left)).symm).hom.as
    have hmod1 : ∀ U, IsIso (mod1.app U) := fun U => by
      let compIso := jIso ≪≫ (ρ_ (show P.X.toSchPseudofunctor ⟶ X.toStackOver.X.toSchPseudofunctor
        from fstOver.left)).symm
      change IsIso (compIso.hom.as.app U)
      exact ⟨compIso.inv.as.app U,
        congrArg (fun m => m.as.app U) compIso.hom_inv_id,
        congrArg (fun m => m.as.app U) compIso.inv_hom_id⟩
    exact (flat_pure_of_equiv pUnder fstOver e
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr (fun T => hequiv (op T)))
      idX hidEquiv mod1 hmod1 hPDM X.isDM).2.2 1 hFstFP.1 hFstFP.2
  have hπSep : IsRepresentableWith IsSeparatedHom πA1.left :=
    schemeStackMap_isRepresentableWith_isSeparatedHom A1Sch.hom
  have hePtInst : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (ePt.left.app a).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff ePt.left).mp hePt T
  let Ept := ePt.left.equivalenceOfIsEquivalence
  have hπePtSep : IsRepresentableWith IsSeparatedHom (πA1.left.vcomp ePt.left) :=
    isRepresentableWith_postcomp_of_equivalenceData hπSep Ept.hom Ept.inv
      Ept.unit.symm Ept.counit
  have htoPtA1Sep : IsRepresentableWith IsSeparatedHom toPtA1.left :=
    isRepresentableWith_of_equiv_precomp eA1.left
      (fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff eA1.left).mp heA1 T)
      isoSq hπePtSep
  have hpSep : IsRepresentableWith IsSeparatedHom pUnder.left :=
    isRepresentableWith_fst_of_isTwoCartesian hCart htoPtA1Sep
  obtain ⟨hspUnder⟩ := coherentActionUnderlyingMap_comp_id_iso Tgrp
    X.stack.property.1 L.stack.property.1
    X.stack.property.2 L.stack.property.2 X.action L.action s p hsp.some
  have hsClosed : Stack.IsClosedImmersion sUnder.left :=
    isClosedImmersion_of_isSeparated_section_stack hspUnder hpSep
  have hsProper : IsProperMorphismDMStacks X.isDM L.isDM sUnder :=
    isProperMorphismDMStacks_of_isClosedImmersion X.isDM L.isDM sUnder hsClosed
  exact ⟨hpFP.1, hpFP.2, hsProper, hsp⟩

end HodgeAtoms.Stack
