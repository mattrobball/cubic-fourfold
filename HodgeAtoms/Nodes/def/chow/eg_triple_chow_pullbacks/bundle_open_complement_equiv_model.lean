module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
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
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_assembly
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_fields
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section EdidinGrahamBundleAssembly

/-- Scheme-level mixed-quotient bundle and open/closed complement data for a pair of
Edidin-Graham stable pairs `(a, b)`. -/
structure EGMixedQuotientModel
    {K : Type u} [Field K] (t : ℕ) (v d : ℤ)
    (a b : EdidinGrahamStablePair (K := K) t v d) where
  X_Vb : FppfSliceStack (Spec (CommRingCat.of K))
  X_Ub : FppfSliceStack (Spec (CommRingCat.of K))
  X_Pt : FppfSliceStack (Spec (CommRingCat.of K))
  A_Vb : CoherentGroupPresheafAction
    (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X_Vb.val
  A_Ub : CoherentGroupPresheafAction
    (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X_Ub.val
  A_Pt : CoherentGroupPresheafAction
    (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X_Pt.val
  hAVb : A_Vb.action =
    (@schemeActionPoints (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
        (Spec (CommRingCat.of K))))
      b.pair.action ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  hAUb : letI := b.pair.action
    A_Ub.action =
    (@schemeActionPoints (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      b.pair.openTorsor.E b.pair.openTorsor.act ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  hAPt : A_Pt.action =
    (@schemeActionPoints (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (Over.mk (𝟙 (Spec (CommRingCat.of K))))
      (ModObj.trivialAction (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))).X
        (Over.mk (𝟙 (Spec (CommRingCat.of K))))) ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  E_snd0 : Bicategory.Equivalence
    (@stackActionMixedQuotient (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Pt A_Pt a.pair.quotient a.pair.torsorObject).X.toSchPseudofunctor
    (schemeStack a.pair.quotient.left).toSchPseudofunctor
  hE_snd0_hom : E_snd0.hom = (@stackActionMixedQuotientToBase (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Pt A_Pt a.pair.quotient a.pair.torsorObject).left
  E_0 : StackFiniteLocallyFreeModule
    (@stackActionMixedQuotient (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Pt A_Pt a.pair.quotient a.pair.torsorObject).X
  hE0_rank : ∀ (x : (@stackActionMixedQuotient (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Pt A_Pt a.pair.quotient a.pair.torsorObject).X.toSchPseudofunctor.CoGrothendieck) (pt : x.base),
    (E_0.pullback x).rank pt = b.pair.dimension
  fields_0 : BundleTotalGeographyFields
    (@stackActionMixedQuotient (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Pt A_Pt a.pair.quotient a.pair.torsorObject).X E_0
  hfields0_total : fields_0.total =
    (@stackActionMixedQuotient (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Vb A_Vb a.pair.quotient a.pair.torsorObject).X
  hfields0_proj : fields_0.proj ≍
    (@stackActionMixedQuotientMap (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Vb A_Vb a.pair.quotient a.pair.torsorObject X_Pt A_Pt
      (eqToHom hAVb ≫ @schemeActionMapStrongTrans (Spec (CommRingCat.of K))
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K))))
        (Over.mk (𝟙 (Spec (CommRingCat.of K))))
        b.pair.action
        (ModObj.trivialAction (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))).X
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
        (Over.homMk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K))) (Category.comp_id _))
        (@toPoint_isModHom (Spec (CommRingCat.of K))
          (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
          (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
            (Spec (CommRingCat.of K)))) b.pair.action) ≫
        eqToHom hAPt.symm)).left
  E_ab : Scheme.{u}
  Ω_ab : Scheme.{u}
  Z_ab : Scheme.{u}
  π_Eab : E_ab ⟶ a.pair.quotient.left
  ι_Ω : Ω_ab ⟶ E_ab
  hΩ_open : IsOpenImmersion ι_Ω
  ι_Z : Z_ab ⟶ E_ab
  hZ_cl : AlgebraicGeometry.IsClosedImmersion ι_Z
  hπ_Eab_lft : LocallyOfFiniteType π_Eab
  Z_sch : ClosedSubstack (schemeStack E_ab)
  hZ_range : Set.range ι_Z = (Set.range ι_Ω)ᶜ
  hZ_iff : ∀ (T : Scheme.{u}) (g : T ⟶ E_ab),
    Z_sch.objects.prop ⟨op T⟩ ⟨⟨g⟩⟩ ↔ ∃ u : T ⟶ Z_ab, u ≫ ι_Z = g
  hΩ_iff : ∀ (T : Scheme.{u}) (g : T ⟶ E_ab),
    (Z_sch.openComplementObjects (schemeStack E_ab)).prop ⟨op T⟩ ⟨⟨g⟩⟩ ↔
      ∃ u : T ⟶ Ω_ab, u ≫ ι_Ω = g
  t_V0 : (schemeStack E_ab).toSchPseudofunctor ⟶
    (@stackActionMixedQuotient (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Vb A_Vb a.pair.quotient a.pair.torsorObject).X.toSchPseudofunctor
  t_U0 : (schemeStack Ω_ab).toSchPseudofunctor ⟶
    (@stackActionMixedQuotient (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Ub A_Ub a.pair.quotient a.pair.torsorObject).X.toSchPseudofunctor
  ht_V0_equiv : StackInGroupoids.Hom.IsFiberwiseEquiv t_V0
  ht_U0_equiv : StackInGroupoids.Hom.IsFiberwiseEquiv t_U0
  hp0_snd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (@stackActionMixedQuotient (Spec (CommRingCat.of K))
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
        X_Vb A_Vb a.pair.quotient a.pair.torsorObject).X.toSchPseudofunctor)
      (G := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor))
    (@stackActionMixedQuotientToBase (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Vb A_Vb a.pair.quotient a.pair.torsorObject).left
    ((@stackActionMixedQuotientMap (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Vb A_Vb a.pair.quotient a.pair.torsorObject X_Pt A_Pt
      (eqToHom hAVb ≫ @schemeActionMapStrongTrans (Spec (CommRingCat.of K))
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K))))
        (Over.mk (𝟙 (Spec (CommRingCat.of K))))
        b.pair.action
        (ModObj.trivialAction (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))).X
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
        (Over.homMk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K))) (Category.comp_id _))
        (@toPoint_isModHom (Spec (CommRingCat.of K))
          (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
          (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
            (Spec (CommRingCat.of K)))) b.pair.action) ≫
        eqToHom hAPt.symm)).left.vcomp
      (@stackActionMixedQuotientToBase (Spec (CommRingCat.of K))
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
        X_Pt A_Pt a.pair.quotient a.pair.torsorObject).left)
  ht_V0_p0 : t_V0 ≫
    (@stackActionMixedQuotientMap (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Vb A_Vb a.pair.quotient a.pair.torsorObject X_Pt A_Pt
      (eqToHom hAVb ≫ @schemeActionMapStrongTrans (Spec (CommRingCat.of K))
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K))))
        (Over.mk (𝟙 (Spec (CommRingCat.of K))))
        b.pair.action
        (ModObj.trivialAction (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))).X
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
        (Over.homMk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K))) (Category.comp_id _))
        (@toPoint_isModHom (Spec (CommRingCat.of K))
          (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
          (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
            (Spec (CommRingCat.of K)))) b.pair.action) ≫
        eqToHom hAPt.symm)).left ≅
    schemeStackMap π_Eab ≫ E_snd0.inv
  ht_V0_Ba : t_V0 ≫ (@stackActionMixedQuotientToBase (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Vb A_Vb a.pair.quotient a.pair.torsorObject).left ≅
    schemeStackMap π_Eab
  ht_U0_j0 : letI := b.pair.action
    t_U0 ≫
    (@stackActionMixedQuotientMap (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Ub A_Ub a.pair.quotient a.pair.torsorObject X_Vb A_Vb
      (eqToHom hAUb ≫ @schemeActionMapStrongTrans (Spec (CommRingCat.of K))
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        b.pair.openTorsor.E
        (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K))))
        b.pair.openTorsor.act b.pair.action b.pair.openTorsor.eps b.pair.openTorsor.isEquivariant ≫
        eqToHom hAVb.symm)).left ≅
    schemeStackMap ι_Ω ≫ t_V0
  ht_U0_Ba : t_U0 ≫ (@stackActionMixedQuotientToBase (Spec (CommRingCat.of K))
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
      (splitTorus_isAffineHom t) (splitTorus_flat t) (splitTorus_locallyOfFinitePresentation t)
      X_Ub A_Ub a.pair.quotient a.pair.torsorObject).left ≅
    schemeStackMap (ι_Ω ≫ π_Eab)

/-- The space representing the bundle projection of `fields` over a scheme `T` is a scheme
`E` locally of finite type over `T`. -/
private lemma egBundleSpaceRep_scheme {X : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule X} (fields : BundleTotalGeographyFields X E)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) {r : ℕ}
    (hr : ∀ (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (pt : x.base),
      (E.pullback x).rank pt = r) :
    ∃ (E_T : Scheme.{u}) (π : E_T ⟶ T) (R : SpaceRep fields.proj t)
      (hS : R.space = yoneda.obj E_T), LocallyOfFiniteType π ∧
        eqToHom hS.symm ≫ R.toBase = yoneda.map π := by
  obtain ⟨R, hS, hB⟩ := bundle_spaceRep_of_fields fields T t
  refine ⟨_, _, R, hS, ?_, hB⟩
  have := totalSpaceScheme_smoothOfRelativeDimension
    (E.pullback ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩) (hr _ )
  have : Smooth ((totalSpaceScheme T).obj
      (E.pullback ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩)).hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r _
  exact (inferInstance : LocallyOfFiniteType ((totalSpaceScheme T).obj
      (E.pullback ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩)).hom)

/-- Pasting a 2-commutative square with a cell: from `f ≫ j ≅ g ≫ tV` and `t ≫ g ≅ x`, get
`(t ≫ f) ≫ j ≅ x ≫ tV`. -/
private lemma egCell_square {B : Type*} [Bicategory B] {a P b c d : B}
    {t : a ⟶ P} {f : P ⟶ b} {g : P ⟶ d} {j : b ⟶ c} {tV : d ⟶ c} {x : a ⟶ d}
    (comm : f ≫ j ≅ g ≫ tV) (hg : t ≫ g ≅ x) : Nonempty ((t ≫ f) ≫ j ≅ x ≫ tV) :=
  ⟨α_ t f j ≪≫ Bicategory.whiskerLeftIso t comm ≪≫ (α_ t g tV).symm ≪≫
    Bicategory.whiskerRightIso hg tV⟩

/-- Pasting of 2-cells: from `sU ≅ j ≫ sV`, `t ≫ j ≅ x ≫ tV`, `tV ≫ sV ≅ m` and `x ≫ m ≅ m'`,
get `t ≫ sU ≅ m'`. -/
private lemma egCell_paste {B : Type*} [Bicategory B] {a b c d e : B}
    {t : a ⟶ b} {j : b ⟶ c} {sU : b ⟶ e} {sV : c ⟶ e} {x : a ⟶ d} {tV : d ⟶ c}
    {m : d ⟶ e} {m' : a ⟶ e}
    (hj : sU ≅ j ≫ sV) (h1 : t ≫ j ≅ x ≫ tV) (h2 : tV ≫ sV ≅ m) (h3 : x ≫ m ≅ m') :
    Nonempty (t ≫ sU ≅ m') :=
  ⟨Bicategory.whiskerLeftIso t hj ≪≫ (α_ t j sV).symm ≪≫ Bicategory.whiskerRightIso h1 sV ≪≫
    α_ x tV sV ≪≫ Bicategory.whiskerLeftIso x h2 ≪≫ h3⟩

/-- Pasting of 2-cells ending in an identity: from `sU ≅ j ≫ sV`, `t ≫ j ≅ x ≫ tV` and
`tV ≫ sV ≅ 𝟙`, get `t ≫ sU ≅ x`. -/
private lemma egCell_paste_id {B : Type*} [Bicategory B] {a b c d : B}
    {t : a ⟶ b} {j : b ⟶ c} {sU : b ⟶ d} {sV : c ⟶ d} {x : a ⟶ d} {tV : d ⟶ c}
    (hj : sU ≅ j ≫ sV) (h1 : t ≫ j ≅ x ≫ tV) (h2 : tV ≫ sV ≅ 𝟙 d) :
    Nonempty (t ≫ sU ≅ x) :=
  egCell_paste hj h1 h2 (ρ_ x)

/-- The stack map induced by the inverse of an isomorphism of presheaves is an equivalence on
each fibre. -/
private lemma egOfPresheafMap_inv_isEquiv {P Q : Scheme.{u}ᵒᵖ ⥤ Type u} (e : P ≅ Q)
    (T : Scheme.{u}) :
    ((Pseudofunctor.ofPresheafMap.{u + 1} e.inv).app ⟨op T⟩).toFunctor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk
    ((Pseudofunctor.ofPresheafMap.{u + 1} e.inv).app ⟨op T⟩).toFunctor
    ((Pseudofunctor.ofPresheafMap.{u + 1} e.hom).app ⟨op T⟩).toFunctor
    (NatIso.ofComponents (fun x => discreteCat_iso_of_eq (by
      change x.down.as = (e.inv ≫ e.hom).app (op T) x.down.as
      rw [e.inv_hom_id]; rfl)) (fun _ => Discrete.hom_eq))
    (NatIso.ofComponents (fun x => discreteCat_iso_of_eq (by
      change (e.hom ≫ e.inv).app (op T) x.down.as = x.down.as
      rw [e.hom_inv_id]; rfl)) (fun _ => Discrete.hom_eq))).isEquivalence_functor

/-- The stack map induced by an equality of presheaves is an equivalence on each fibre. -/
private lemma egEqToHom_ofPresheaf_isEquiv {P Q : Scheme.{u}ᵒᵖ ⥤ Type u} (h : P = Q)
    (T : Scheme.{u}) :
    ((eqToHom (congrArg (fun F => Pseudofunctor.ofPresheaf.{u + 1} F) h)).app
      ⟨op T⟩).toFunctor.IsEquivalence := by
  subst h; exact (CategoryTheory.Equivalence.refl).isEquivalence_functor

/-- If `t : h_E → V` is an equivalence on each fibre, a fibrewise equivalence `a` from a scheme
stack to the space representing `U ×_V h_E`, followed by the first projection, is a fibrewise
equivalence to `U`. -/
private lemma egSpaceRep_fst_isFiberwiseEquiv {U V : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom U V) {E Ω : Scheme.{u}}
    (t : (schemeStack E).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (ht : ∀ T : Scheme.{u}, (t.app ⟨op T⟩).toFunctor.IsEquivalence) (R : SpaceRep j t)
    (a : (schemeStack Ω).toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{u + 1} R.space)
    (ha : ∀ T : Scheme.{u}, (a.app ⟨op T⟩).toFunctor.IsEquivalence) :
    StackInGroupoids.Hom.IsFiberwiseEquiv
      ((a ≫ R.bicategoricalEquivalence.hom) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j t) := by
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  have h2 : (R.bicategoricalEquivalence.hom.app ⟨op T⟩).toFunctor.IsEquivalence :=
    R.isEquivalence (op T)
  have h3 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j t).app ⟨op T⟩).toFunctor.IsEquivalence :=
    @catPullback_fst_isEquiv _ _ _ _ _ _ (j.app ⟨op T⟩).toFunctor (t.app ⟨op T⟩).toFunctor (ht T)
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (ha T) h2) h3

/-- For a representing space isomorphic to a scheme `Ω`, the second projection of `U ×_V h_E`
restricted to `h_Ω` is the stack map of the scheme morphism `Ω → E` given by the projection. -/
private lemma egSpaceRep_snd_iso {U V : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom U V) {E Ω : Scheme.{u}}
    (t : (schemeStack E).toSchPseudofunctor ⟶ V.toSchPseudofunctor) (R : SpaceRep j t)
    (e : R.space ≅ yoneda.obj Ω) (i : Ω ⟶ E) (hi : yoneda.map i = e.inv ≫ R.toBase) :
    Nonempty ((((Pseudofunctor.ofPresheafMap.{u + 1} e.inv :
        (schemeStack Ω).toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{u + 1} R.space) ≫
        R.bicategoricalEquivalence.hom) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t) ≅
      schemeStackMap i) :=
  ⟨strongTrans_iso_of_schemeStack (Over.mk i) _ _ (discreteCat_iso_of_eq
    (congrArg (fun τ => τ.app (op Ω) (𝟙 Ω)) hi.symm))⟩

/-- For a representing space equal to the functor of points of a scheme `E`, the second
projection of `V ×_M h_B` restricted to `h_E` is the stack map of the projection `E → B`. -/
private lemma egSpaceRep_snd_iso_of_eq {M V : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom V M) {B E : Scheme.{u}}
    (s : (schemeStack B).toSchPseudofunctor ⟶ M.toSchPseudofunctor) (R : SpaceRep p s)
    (hS : R.space = yoneda.obj E) (π : E ⟶ B) (hB : eqToHom hS.symm ≫ R.toBase = yoneda.map π) :
    Nonempty ((((eqToHom (congrArg (fun F => Pseudofunctor.ofPresheaf.{u + 1} F) hS.symm) :
        (schemeStack E).toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{u + 1} R.space) ≫
        R.bicategoricalEquivalence.hom) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p s) ≅
      schemeStackMap π) := by
  refine ⟨strongTrans_iso_of_schemeStack (Over.mk π) _ _ (discreteCat_iso_of_eq ?_)⟩
  have hgen : ∀ {P Q : Scheme.{u}ᵒᵖ ⥤ Type u} (h : P = Q)
      (eF : Pseudofunctor.ofPresheaf.{u + 1} Q ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p s)
      (x : P.obj (op E)),
      (((eqToHom (congrArg (fun F => Pseudofunctor.ofPresheaf.{u + 1} F) h) ≫ eF).app
        ⟨op E⟩).toFunctor.obj ⟨⟨x⟩⟩).snd.down.as =
        ((eF.app ⟨op E⟩).toFunctor.obj ⟨⟨(eqToHom h).app (op E) x⟩⟩).snd.down.as := by
    rintro P _ rfl _ _; rfl
  have h1 := hgen hS.symm R.bicategoricalEquivalence.hom (𝟙 E)
  have h2 := congrArg (fun τ => τ.app (op E) (𝟙 E)) hB
  exact h1.trans (h2.trans (Category.id_comp π).symm)

/-- The total space of the vector bundle `p : V → M` over a scheme `B` mapping to `M` by a
fibrewise equivalence `s` is a scheme `E`, locally of finite type over `B`, with a fibrewise
equivalence `E → V` over `s`. -/
private lemma egModel_bundle {S : Scheme.{u}} {M V : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom V M) (r : ℕ) (hp : IsStackVectorBundleProjection p r)
    (B : Over S) (s : (schemeStack B.left).toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (hs : ∀ X, (s.app X).toFunctor.IsEquivalence)
    (snd_V : V.toSchPseudofunctor ⟶ (schemeStack B.left).toSchPseudofunctor)
    (snd_0 : M.toSchPseudofunctor ⟶ (schemeStack B.left).toSchPseudofunctor)
    (hp_snd : snd_V ≅ p ≫ snd_0) (hcounit : s ≫ snd_0 ≅ 𝟙 _) :
    ∃ (E_0 : StackFiniteLocallyFreeModule M)
      (_ : ∀ (x : Pseudofunctor.CoGrothendieck M.toSchPseudofunctor) (pt : x.base),
        (E_0.pullback x).rank pt = r)
      (fields : BundleTotalGeographyFields M E_0) (_ : fields.total = V) (_ : fields.proj ≍ p)
      (E_ab : Scheme.{u}) (π : E_ab ⟶ B.left)
      (t_V0 : (schemeStack E_ab).toSchPseudofunctor ⟶ V.toSchPseudofunctor),
      LocallyOfFiniteType π ∧ StackInGroupoids.Hom.IsFiberwiseEquiv t_V0 ∧
      Nonempty (t_V0 ≫ p ≅ schemeStackMap π ≫ s) ∧
      Nonempty (t_V0 ≫ snd_V ≅ schemeStackMap π) := by
  obtain ⟨E_0, hE0_rank, univ_0, hrepr_0⟩ :=
    exists_fields_of_vectorBundleProjection p r hp
  obtain ⟨E_ab, π_Eab, R_V0, hSpace_V0, hπ_Eab_lft, hBase_V0⟩ :=
    egBundleSpaceRep_scheme (⟨V, p, univ_0, hrepr_0⟩ : BundleTotalGeographyFields M E_0)
      B.left s hE0_rank
  obtain ⟨c0⟩ := egSpaceRep_snd_iso_of_eq p s R_V0 hSpace_V0 π_Eab hBase_V0
  obtain ⟨c1⟩ := egCell_square (twoFibreProductComm.{u, u + 1} p s) c0
  obtain ⟨c2⟩ := egCell_paste_id hp_snd c1 hcounit
  exact ⟨E_0, hE0_rank, ⟨V, p, univ_0, hrepr_0⟩, rfl, HEq.rfl, E_ab, π_Eab, _, hπ_Eab_lft,
    egSpaceRep_fst_isFiberwiseEquiv p s (fun T => hs ⟨op T⟩) R_V0
      (eqToHom (congrArg (fun F => Pseudofunctor.ofPresheaf.{u + 1} F) hSpace_V0.symm))
      (egEqToHom_ofPresheaf_isEquiv hSpace_V0.symm), ⟨c1⟩, ⟨c2⟩⟩

/-- An open immersion `j : U → V` of stacks, pulled back along a fibrewise equivalence from a
scheme `E` to `V`, is an open subscheme `Ω ⊆ E` with a fibrewise equivalence `Ω → U` over `j`. -/
private lemma egModel_open {S : Scheme.{u}} {U V : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom U V)
    (hj : representableOpenImmersion V.toSchPseudofunctor U.toSchPseudofunctor j)
    (B : Over S) (E_ab : Scheme.{u}) (π_Eab : E_ab ⟶ B.left)
    (t_V0 : (schemeStack E_ab).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (ht_V0_equiv : StackInGroupoids.Hom.IsFiberwiseEquiv t_V0)
    (snd_V : V.toSchPseudofunctor ⟶ (schemeStack B.left).toSchPseudofunctor)
    (snd_U : U.toSchPseudofunctor ⟶ (schemeStack B.left).toSchPseudofunctor)
    (hj_snd : snd_U ≅ j ≫ snd_V) (ht_V0_Ba : t_V0 ≫ snd_V ≅ schemeStackMap π_Eab) :
    ∃ (Ω_ab : Scheme.{u}) (ι_Ω : Ω_ab ⟶ E_ab)
      (t_U0 : (schemeStack Ω_ab).toSchPseudofunctor ⟶ U.toSchPseudofunctor),
      IsOpenImmersion ι_Ω ∧ StackInGroupoids.Hom.IsFiberwiseEquiv t_U0 ∧
      Nonempty (t_U0 ≫ j ≅ schemeStackMap ι_Ω ≫ t_V0) ∧
      Nonempty (t_U0 ≫ snd_U ≅ schemeStackMap (ι_Ω ≫ π_Eab)) := by
  obtain ⟨R_U0, Ω_ab, e_Ω, hΩ_open⟩ := hj.2.2 E_ab t_V0
  obtain ⟨c0⟩ := egSpaceRep_snd_iso j t_V0 R_U0 e_Ω _ (yoneda.map_preimage _)
  obtain ⟨c1⟩ := egCell_square (twoFibreProductComm.{u, u + 1} j t_V0) c0
  have c3 : Iso (C := (schemeStack Ω_ab).toSchPseudofunctor ⟶
        (schemeStack B.left).toSchPseudofunctor)
      ((schemeStackMap (yoneda.preimage (e_Ω.inv ≫ R_U0.toBase)) :
          (schemeStack Ω_ab).toSchPseudofunctor ⟶
            (schemeStack E_ab).toSchPseudofunctor) ≫ schemeStackMap π_Eab)
      (schemeStackMap ((yoneda.preimage (e_Ω.inv ≫ R_U0.toBase)) ≫ π_Eab)) :=
    eqToIso (schemeStackMap_comp_eq (yoneda.preimage (e_Ω.inv ≫ R_U0.toBase)) π_Eab).symm
  obtain ⟨c2⟩ := egCell_paste hj_snd c1 ht_V0_Ba c3
  exact ⟨Ω_ab, _, _, hΩ_open,
    egSpaceRep_fst_isFiberwiseEquiv j t_V0
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff t_V0).mp ht_V0_equiv) R_U0
      (Pseudofunctor.ofPresheafMap.{u + 1} e_Ω.inv) (egOfPresheafMap_inv_isEquiv e_Ω), ⟨c1⟩, ⟨c2⟩⟩
/-- Construct the scheme-level mixed-quotient bundle `E_ab → B_a`, open subscheme `Ω_ab ↪ E_ab`,
and complementary closed subscheme `Z_ab ↪ E_ab` for two Edidin-Graham stable pairs `(a, b)`. -/
lemma eg_mixed_quotient_scheme_model
    {K : Type u} [Field K] (t : ℕ) (v d : ℤ)
    (a b : EdidinGrahamStablePair (K := K) t v d) :
    Nonempty (EGMixedQuotientModel t v d a b) := by
  let S := Spec (CommRingCat.of K)
  let Tgrp := TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
  let B_a := a.pair.quotient
  have : IsAffineHom (Grp.X Tgrp).hom := splitTorus_isAffineHom t
  have : Flat (Grp.X Tgrp).hom := splitTorus_flat t
  have : LocallyOfFinitePresentation (Grp.X Tgrp).hom := splitTorus_locallyOfFinitePresentation t
  let V_b : Over S := Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) S) ↘ S)
  let _ : ModObj Tgrp.X V_b := b.pair.action
  let U_b : Over S := b.pair.openTorsor.E
  let Pt : Over S := Over.mk (𝟙 S)
  let _ : ModObj Tgrp.X U_b := b.pair.openTorsor.act
  let _ : ModObj Tgrp.X Pt := ModObj.trivialAction Tgrp.X Pt
  have : IsModHom Tgrp.X b.pair.openTorsor.eps := b.pair.openTorsor.isEquivariant
  have : IsOpenImmersion b.pair.openTorsor.eps.left := b.pair.isOpen
  let toPt : V_b ⟶ Pt := Over.homMk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) S) ↘ S)
    (Category.comp_id _)
  have : IsModHom (Grp.X Tgrp) toPt := toPoint_isModHom Tgrp V_b
  obtain ⟨X_Vb, A_Vb, hXVb, hAVb, _⟩ := stackActionQuotient_ofScheme Tgrp V_b
  obtain ⟨X_Ub, A_Ub, hXUb, hAUb, _⟩ := stackActionQuotient_ofScheme Tgrp U_b
  obtain ⟨X_Pt, A_Pt, hXPt, hAPt, _⟩ := stackActionQuotient_ofScheme Tgrp Pt
  let f_p : A_Vb.action ⟶ A_Pt.action :=
    eqToHom hAVb ≫ schemeActionMapStrongTrans Tgrp toPt ≫ eqToHom hAPt.symm
  let f_j : A_Ub.action ⟶ A_Vb.action :=
    eqToHom hAUb ≫ schemeActionMapStrongTrans Tgrp b.pair.openTorsor.eps ≫ eqToHom hAVb.symm
  let P_a := a.pair.torsorObject
  let V_0 := stackActionMixedQuotient Tgrp X_Vb A_Vb B_a P_a
  let U_0 := stackActionMixedQuotient Tgrp X_Ub A_Ub B_a P_a
  let M_0 := stackActionMixedQuotient Tgrp X_Pt A_Pt B_a P_a
  let p_0 := stackActionMixedQuotientMap Tgrp X_Vb A_Vb B_a P_a X_Pt A_Pt f_p
  let j_0 := stackActionMixedQuotientMap Tgrp X_Ub A_Ub B_a P_a X_Vb A_Vb f_j
  let snd_0 := stackActionMixedQuotientToBase Tgrp X_Pt A_Pt B_a P_a
  let snd_V0 := stackActionMixedQuotientToBase Tgrp X_Vb A_Vb B_a P_a
  let snd_U0 := stackActionMixedQuotientToBase Tgrp X_Ub A_Ub B_a P_a
  have hlin_Vb : IsCoherentActionLinearizedVectorBundle Tgrp f_p b.pair.dimension :=
    linearAction_isCoherentActionLinearizedVectorBundle Tgrp b.pair.dimension
      b.pair.action b.pair.linear A_Vb A_Pt hAVb hAPt f_p rfl
  have hp_0 : IsStackVectorBundleProjection p_0.left b.pair.dimension :=
    stackActionMixedQuotientMap_vectorBundle Tgrp X_Vb X_Pt A_Vb A_Pt f_p B_a P_a
      b.pair.dimension hlin_Vb
  have hj_under : representableOpenImmersion _ _
      (coherentActionUnderlyingMap Tgrp X_Ub A_Ub X_Vb A_Vb f_j).left :=
    coherentActionUnderlyingMap_openImmersion Tgrp b.pair.openTorsor.eps
      X_Ub X_Vb A_Ub A_Vb hXUb hXVb hAUb hAVb f_j rfl
  have hj_0 : representableOpenImmersion _ _ j_0.left :=
    (stackActionMixedQuotientMap_properties Tgrp X_Ub X_Vb A_Ub A_Vb f_j B_a P_a).2.2.1 hj_under
  have hsnd_0 : snd_0.left.IsFiberwiseEquiv := by
    dsimp only [snd_0]
    rw [stackActionMixedQuotientToBase_def]
    exact stackActionMixedQuotient_pointSnd_isFiberwiseEquiv Tgrp X_Pt A_Pt hAPt B_a P_a
  have hp0_snd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := V_0.X.toSchPseudofunctor)
      (G := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))).X.toSchPseudofunctor))
      snd_V0.left (p_0.left.vcomp snd_0.left) := by
    dsimp only [snd_V0, p_0, snd_0]
    rw [stackActionMixedQuotientToBase_def, stackActionMixedQuotientToBase_def,
      stackActionMixedQuotientMap_eq]
    exact (StackOver.twoFibreProductBaseChangeCells _ _ _ _ _).2
  have hj0_snd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U_0.X.toSchPseudofunctor)
      (G := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))).X.toSchPseudofunctor))
      snd_U0.left (j_0.left.vcomp snd_V0.left) := by
    dsimp only [snd_U0, j_0, snd_V0]
    rw [stackActionMixedQuotientToBase_def, stackActionMixedQuotientToBase_def,
      stackActionMixedQuotientMap_eq]
    exact (StackOver.twoFibreProductBaseChangeCells _ _ _ _ _).2
  have hsnd0_inst : ∀ bb : LocallyDiscrete Scheme.{u}ᵒᵖ, (snd_0.left.app bb).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff snd_0.left).mp hsnd_0 T
  let E_snd0 := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ snd_0.left hsnd0_inst
  let s_0 : (schemeStack B_a.left).toSchPseudofunctor ⟶ M_0.X.toSchPseudofunctor := E_snd0.inv
  obtain ⟨E_0, hE0_rank, fields_0, htot, hproj, E_ab, π_Eab, t_V0, hπ_Eab_lft, ht_V0_equiv,
    ⟨ht_V0_p0⟩, ⟨ht_V0_Ba⟩⟩ := egModel_bundle p_0.left b.pair.dimension hp_0 B_a s_0
      (strongTrans_equiv_inv_isEquiv E_snd0) snd_V0.left snd_0.left hp0_snd E_snd0.counit
  obtain ⟨Ω_ab, ι_Ω, t_U0, hΩ_open, ht_U0_equiv, ⟨ht_U0_j0⟩, ⟨ht_U0_Ba⟩⟩ :=
    egModel_open j_0.left hj_0 B_a E_ab π_Eab t_V0 ht_V0_equiv snd_V0.left snd_U0.left hj0_snd
      ht_V0_Ba
  have : IsOpenImmersion ι_Ω := hΩ_open
  obtain ⟨Z_ab, ι_Z, hZ_cl, Z_sch, hZ_range, hZ_iff, hΩ_iff⟩ :=
    openImmersion_complement_closedSubstack ι_Ω
  exact ⟨⟨X_Vb, X_Ub, X_Pt, A_Vb, A_Ub, A_Pt, hAVb, hAUb, hAPt, E_snd0, rfl,
    E_0, hE0_rank, fields_0, htot, hproj, E_ab, Ω_ab, Z_ab, π_Eab, ι_Ω, hΩ_open,
    ι_Z, hZ_cl, hπ_Eab_lft, Z_sch, hZ_range, hZ_iff, hΩ_iff,
    t_V0, t_U0, ht_V0_equiv, ht_U0_equiv, hp0_snd, ht_V0_p0, ht_V0_Ba, ht_U0_j0, ht_U0_Ba⟩⟩

/-- General form of the scheme-level mixed-quotient model for a linear action on affine space
and an invariant open subscheme. The proof is the same construction as
`eg_mixed_quotient_scheme_model`, with the stable pair `b` replaced by arbitrary linear
action data. -/
lemma eg_mixed_quotient_open_scheme_model_linear
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (r : ℕ)
    (actionV : ModObj (M := G.X)
      (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)))
    (hlinV : EdidinGrahamLinearAction S G.X r actionV)
    (U : Over S) [actionU : ModObj (M := G.X) U]
    (eps : U ⟶ Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S))
    [hmod_eps : IsModHom G.X eps] [hopen_eps : IsOpenImmersion eps.left]
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B) :
    let V : Over S := Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)
    letI : ModObj (M := G.X) V := actionV
    ∃ (E_ab : Scheme.{u}) (π_Eab : E_ab ⟶ B.left)
      (R_scheme : Scheme.{u}) (ι_R : R_scheme ⟶ E_ab),
      LocallyOfFiniteType π_Eab ∧ IsOpenImmersion ι_R := by
  dsimp only
  let V : Over S := Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)
  let Pt : Over S := Over.mk (𝟙 S)
  letI : ModObj (M := G.X) V := actionV
  letI : ModObj (M := G.X) U := actionU
  letI : ModObj (M := G.X) Pt := ModObj.trivialAction G.X Pt
  letI : ModObj (M := G.X) P.E := P.act
  let toPt : V ⟶ Pt := Over.homMk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)
    (Category.comp_id _)
  have htoPt : IsModHom G.X toPt := toPoint_isModHom G V
  have hmod_eps' : IsModHom G.X eps := hmod_eps
  have hopen_eps' : IsOpenImmersion eps.left := hopen_eps
  obtain ⟨X_V, A_V, hXV, hAV, _⟩ := stackActionQuotient_ofScheme G V
  obtain ⟨X_U, A_U, hXU, hAU, _⟩ := stackActionQuotient_ofScheme G U
  obtain ⟨X_Pt, A_Pt, hXPt, hAPt, _⟩ := stackActionQuotient_ofScheme G Pt
  let f_p : A_V.action ⟶ A_Pt.action :=
    eqToHom hAV ≫ schemeActionMapStrongTrans G toPt ≫ eqToHom hAPt.symm
  let f_j : A_U.action ⟶ A_V.action :=
    eqToHom hAU ≫ schemeActionMapStrongTrans G eps ≫ eqToHom hAV.symm
  let V_0 := stackActionMixedQuotient G X_V A_V B P
  let U_0 := stackActionMixedQuotient G X_U A_U B P
  let M_0 := stackActionMixedQuotient G X_Pt A_Pt B P
  let p_0 := stackActionMixedQuotientMap G X_V A_V B P X_Pt A_Pt f_p
  let j_0 := stackActionMixedQuotientMap G X_U A_U B P X_V A_V f_j
  let snd_0 := stackActionMixedQuotientToBase G X_Pt A_Pt B P
  let snd_V0 := stackActionMixedQuotientToBase G X_V A_V B P
  let snd_U0 := stackActionMixedQuotientToBase G X_U A_U B P
  have hlin_V : IsCoherentActionLinearizedVectorBundle G f_p r :=
    linearAction_isCoherentActionLinearizedVectorBundle G r actionV hlinV A_V A_Pt hAV hAPt f_p rfl
  have hp_0 : IsStackVectorBundleProjection p_0.left r :=
    stackActionMixedQuotientMap_vectorBundle G X_V X_Pt A_V A_Pt f_p B P r hlin_V
  have hj_under : representableOpenImmersion _ _
      (coherentActionUnderlyingMap G X_U A_U X_V A_V f_j).left :=
    coherentActionUnderlyingMap_openImmersion G eps X_U X_V A_U A_V hXU hXV hAU hAV f_j rfl
  have hj_0 : representableOpenImmersion _ _ j_0.left :=
    (stackActionMixedQuotientMap_properties G X_U X_V A_U A_V f_j B P).2.2.1 hj_under
  have hsnd_0 : snd_0.left.IsFiberwiseEquiv := by
    dsimp only [snd_0]
    rw [stackActionMixedQuotientToBase_def]
    exact stackActionMixedQuotient_pointSnd_isFiberwiseEquiv G X_Pt A_Pt hAPt B P
  have hp0_snd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := V_0.X.toSchPseudofunctor)
      (G := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))).X.toSchPseudofunctor))
      snd_V0.left (p_0.left.vcomp snd_0.left) := by
    dsimp only [snd_V0, p_0, snd_0]
    rw [stackActionMixedQuotientToBase_def, stackActionMixedQuotientToBase_def,
      stackActionMixedQuotientMap_eq]
    exact (StackOver.twoFibreProductBaseChangeCells _ _ _ _ _).2
  have hj0_snd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U_0.X.toSchPseudofunctor)
      (G := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))).X.toSchPseudofunctor))
      snd_U0.left (j_0.left.vcomp snd_V0.left) := by
    dsimp only [snd_U0, j_0, snd_V0]
    rw [stackActionMixedQuotientToBase_def, stackActionMixedQuotientToBase_def,
      stackActionMixedQuotientMap_eq]
    exact (StackOver.twoFibreProductBaseChangeCells _ _ _ _ _).2
  have hsnd0_inst : ∀ bb : LocallyDiscrete Scheme.{u}ᵒᵖ, (snd_0.left.app bb).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff snd_0.left).mp hsnd_0 T
  let E_snd0 := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ snd_0.left hsnd0_inst
  let s_0 : (schemeStack B.left).toSchPseudofunctor ⟶ M_0.X.toSchPseudofunctor := E_snd0.inv
  obtain ⟨E_0, hE0_rank, fields_0, htot, hproj, E_ab, π_Eab, t_V0, hπ_Eab_lft, ht_V0_equiv,
    ⟨ht_V0_p0⟩, ⟨ht_V0_Ba⟩⟩ := egModel_bundle p_0.left r hp_0 B s_0
      (strongTrans_equiv_inv_isEquiv E_snd0) snd_V0.left snd_0.left hp0_snd E_snd0.counit
  obtain ⟨Ω_ab, ι_Ω, t_U0, hΩ_open, ht_U0_equiv, ⟨ht_U0_j0⟩, ⟨ht_U0_Ba⟩⟩ :=
    egModel_open j_0.left hj_0 B E_ab π_Eab t_V0 ht_V0_equiv snd_V0.left snd_U0.left hj0_snd
      ht_V0_Ba
  have : IsOpenImmersion ι_Ω := hΩ_open
  exact ⟨E_ab, π_Eab, Ω_ab, ι_Ω, hπ_Eab_lft, hΩ_open⟩

end EdidinGrahamBundleAssembly

end HodgeAtoms.Stack

