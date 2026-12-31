module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_whisker_left_comp_inv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_assoc_comp_inv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_whisker_comp_inv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_eqtoiso_comp_inv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_whisker_comp_symm_inv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_assoc_hom_comp

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
/-- The right (forward) block for `k` is the ordered composite, in the hom-category
of strong transformations between scheme-stack pseudofunctors ending in `X`, of:
(1) the inverse initial associator for the coproduct inclusion `Sigma.ι A k`, the
map `θ`, and the chart map `Z.left.v`; (2) the right whiskering by `Z.left.v` of
the reversed coproduct-inclusion/`θ` composition comparison
`(Pseudofunctor.ofPresheafMapComp (yoneda.map (Sigma.ι A k)) θ.hom).symm`;
(3) the right whiskering by `Z.left.v` of the equality-induced comparison
`eqToIso (congrArg Pseudofunctor.ofPresheafMap (hpre2 k))`, where `hpre2 k` says
that on presheaves the coproduct inclusion followed by `θ` equals the inverse
presentation `(e k).inv.hom` followed by the underlying map of `f k`;
(4) the right whiskering by `Z.left.v` of the inverse-presentation/`f k`
composition comparison `Pseudofunctor.ofPresheafMapComp (e k).inv.hom
(EtaleSiteHom.φ (f k).left).hom`; (5) the final associator for
`Pseudofunctor.ofPresheafMap (e k).inv.hom`, the underlying map of `f k`, and
`Z.left.v`; and (6) the left whiskering by
`Pseudofunctor.ofPresheafMap (e k).inv.hom` of the inverse `f k` modification
`(EtaleSiteHom.iso (f k).left).symm`. For an arbitrary `T`-valued point `s` of
`A k`, the inverse-transported point is `(e k).inv.hom.app T s`, a point of
`|W' k|` over `T`, and the point equality `hpt` is
`θ.hom.app T (s ≫ Sigma.ι A k) = (EtaleSiteHom.φ (f k).left).hom.app T
((e k).inv.hom.app T s)`, i.e. `θ` applied to the coproduct-inclusion point
`inc_k(s)` equals `f k` applied to `e_k⁻¹(s)`. The component at `s` of the
inverse of this right block is the forward pointwise `f k` isomorphism at
`e_k⁻¹(s)`, followed by the image under the `T`-component of the chart map
`Z.left.v` of `Z` of the morphism induced by the reversed point equality
`hpt.symm`, from the `f k`-side point to the `θ(inc_k(s))` point. Test case:
for a singleton coproduct with identity presentations and a nonidentity
pointwise isomorphism `g` for `f k`, this inverse block reduces to `g`, not
to `g⁻¹`, because inverting the left-whiskered inverse `f k` modification
gives the forward pointwise isomorphism and the other factors are identities. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_right_block_comp"]
theorem leg_hC (X : StackInGroupoids.{u}) {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop} (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P) (K : Type*) (W' : K → Over U) (A : K → Scheme.{u}) [Limits.HasCoproduct A] (e : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (A k)) (V : Over U) (ι : ∀ k, W' k ⟶ V) (ψ : V.left.V ≅ AlgSpace.ofScheme.obj (∐ A)) (Z : Over U) (f : ∀ k, W' k ⟶ Z) (θ : AlgSpace.ofScheme.obj (∐ A) ⟶ Z.left.V) (hpre1 : ∀ k, (yoneda.map (Limits.Sigma.ι A k)) ≫ ψ.inv.hom = (e k).inv.hom ≫ (EtaleSiteHom.φ (ι k).left).hom) (hpre2 : ∀ k, (yoneda.map (Limits.Sigma.ι A k)) ≫ θ.hom = (e k).inv.hom ≫ (EtaleSiteHom.φ (f k).left).hom) (k : K) (T : Scheme.{u}ᵒᵖ) (s : (AlgSpace.ofScheme.obj (A k)).obj.obj T) (hpt : θ.hom.app T (s ≫ Limits.Sigma.ι A k) = (EtaleSiteHom.φ (f k).left).hom.app T ((e k).inv.hom.app T s)) : (((@Bicategory.associator SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (schemeStack (∐ A)).toSchPseudofunctor
        (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor
        (schemeStackMap (Limits.Sigma.ι A k))
        (CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) Z.left.v).symm ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map (Limits.Sigma.ι A k))
          θ.hom).symm Z.left.v ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (hpre2 k))) Z.left.v ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp (e k).inv.hom
          (EtaleSiteHom.φ (f k).left).hom) Z.left.v ≪≫
      @Bicategory.associator SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor
        (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor
        (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom)
        (CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (f k).left).hom)
        Z.left.v ≪≫
      @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor
        X.toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) _ _
        (EtaleSiteHom.iso (f k).left).symm).inv.as.app
        ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk s)) =
      ((f k).left.α T ((e k).inv.hom.app T s)).hom ≫
        (Z.left.v.app ⟨T⟩).toFunctor.map
          (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hpt.symm)) := by
  have hx : (e k).hom.hom.app T ((e k).inv.hom.app T s) = s :=
    congrArg (fun m => m.hom.app T s) (e k).inv_hom_id
  have h1 := leg_hD X U K W' A e V ι ψ Z f θ hpre1 hpre2 k T ((e k).inv.hom.app T s)
  have h2 := leg_cs2p X U K W' A e V ι ψ Z f θ hpre1 hpre2 k T ((e k).inv.hom.app T s)
  have h4 := leg_cs4p X U K W' A e V ι ψ Z f θ hpre1 hpre2 k T s
  have h5 : (((@Bicategory.associator SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor
        (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor
        (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom)
        (CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (f k).left).hom)
        Z.left.v).inv.as.app
        ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ :=
    Functor.associator_inv_app
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom).app ⟨T⟩).toFunctor
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (f k).left).hom).app ⟨T⟩).toFunctor
      (Z.left.v.app ⟨T⟩).toFunctor (ULift.up (Discrete.mk s))
  have h6 := leg_cs6p X U K W' A e V ι ψ Z f θ hpre1 hpre2 k T s
  rw [hx] at h1 h2
  have h3s : (((@Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (hpre2 k))) Z.left.v).inv.as.app
      ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
    (Z.left.v.app ⟨T⟩).toFunctor.map
      (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hpt.symm)) := by
    refine congrArg (Z.left.v.app ⟨T⟩).toFunctor.map ?_
    exact Discrete.hom_eq
  have hc65 := (congrArg₂ (· ≫ ·) h6 h5).trans (Category.comp_id _)
  have hc654 := (congrArg₂ (· ≫ ·) hc65 h4).trans (Category.comp_id _)
  have hc6543 := congrArg₂ (· ≫ ·) hc654 h3s
  have hc65432 := (congrArg₂ (· ≫ ·) hc6543 h2).trans (Category.comp_id _)
  exact (congrArg₂ (· ≫ ·) hc65432 h1).trans (Category.comp_id _)

end HodgeAtoms.Stack
