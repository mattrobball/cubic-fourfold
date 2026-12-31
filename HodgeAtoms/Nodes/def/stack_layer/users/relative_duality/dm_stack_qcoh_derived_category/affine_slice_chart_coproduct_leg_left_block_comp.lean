module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_whisker_comp_symm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_eqtoiso_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_whisker_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_assoc_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_whisker_left_comp

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- At any point of the summand, the left block of the leg comparison acts by
transport along the presentation equality, then by the inverse leg isomorphism. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_left_block_comp"]
theorem leg_hB (X : StackInGroupoids.{u}) {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P) (K : Type*) (W' : K → Over U)
    (A : K → Scheme.{u}) [Limits.HasCoproduct A]
    (e : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (A k))
    (V : Over U) (ι : ∀ k, W' k ⟶ V) (ψ : V.left.V ≅ AlgSpace.ofScheme.obj (∐ A))
    (Z : Over U) (f : ∀ k, W' k ⟶ Z) (θ : AlgSpace.ofScheme.obj (∐ A) ⟶ Z.left.V)
    (hpre1 : ∀ k, yoneda.map (Limits.Sigma.ι A k) ≫ ψ.inv.hom =
      (e k).inv.hom ≫ (EtaleSiteHom.φ (ι k).left).hom)
    (hpre2 : ∀ k, yoneda.map (Limits.Sigma.ι A k) ≫ θ.hom =
      (e k).inv.hom ≫ (EtaleSiteHom.φ (f k).left).hom)
    (k : K) (T : Scheme.{u}ᵒᵖ) (s : T.unop ⟶ A k) :
    let hpt1' : ψ.inv.hom.app T (s ≫ Limits.Sigma.ι A k) =
        (EtaleSiteHom.φ (ι k).left).hom.app T ((e k).inv.hom.app T s) :=
      congrArg (fun m => m.app T s) (hpre1 k)
    (((@Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map (Limits.Sigma.ι A k))
          ψ.inv.hom).symm V.left.v ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (hpre1 k))) V.left.v ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp (e k).inv.hom
          (EtaleSiteHom.φ (ι k).left).hom) V.left.v ≪≫
      @Bicategory.associator SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor
        (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor
        (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom)
        (CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (ι k).left).hom)
        V.left.v ≪≫
      @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor
        X.toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) _ _
        (EtaleSiteHom.iso (ι k).left).symm).hom.as.app
        ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
      (V.left.v.app ⟨T⟩).toFunctor.map
          (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hpt1')) ≫
        ((ι k).left.α T ((e k).inv.hom.app T s)).inv := by
  intro hpt1'
  have h₂ := leg_cs2 X U K W' A e V ι ψ Z f θ hpre1 hpre2 k T.unop s
  have h₃ := leg_cs3 X U K W' A e V ι ψ k (hpre1 k) T s
  have h₄ := leg_cs4 X U K W' A e V ι k T.unop s
  have h₅ := leg_cs5 X U K W' A e V ι k T.unop s
  have h₆ := leg_cs6 X U K W' A e V ι ψ Z f θ hpre1 hpre2 k T s
  have h₅₆ := (congrArg₂ (· ≫ ·) h₅ h₆).trans (Category.id_comp _)
  have h₄₅₆ := (congrArg₂ (· ≫ ·) h₄ h₅₆).trans (Category.id_comp _)
  exact (congrArg₂ (· ≫ ·) h₂ (congrArg₂ (· ≫ ·) h₃ h₄₅₆)).trans (Category.id_comp _)

end HodgeAtoms.Stack
