module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_atlas_length_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-! # Flatness on an atlas of a flat map to a scheme -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `f` be a map from a stack `F` to a scheme `L`, given on an étale atlas `A` of `F` by the
morphism `σ`. For every `τ : T ⟶ L` the fibre product `A ×_L T` is an étale atlas of the 2-fibre
product `F ×_L T`, compatibly with the projections to `T`. -/
theorem exists_atlas_twoFiberProduct {F : StackInGroupoids.{u}} {L T A : Scheme.{u}}
    (f : StackInGroupoids.Hom F (schemeStack L)) (π : StackInGroupoids.Hom (schemeStack A) F)
    (hπE : IsRepresentableWith (HoldsViaSome @Etale) π)
    (hπS : IsRepresentableWith (HoldsViaSome @Surjective) π)
    (σ : A ⟶ L) (hσ : π.vcomp f = HodgeAtoms.schemeStackMap σ) (τ : T ⟶ L) :
    ∃ e : (schemeStack (Limits.pullback σ τ)).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (HodgeAtoms.schemeStackMap τ)),
      IsRepresentableWith (HoldsViaSome @Etale) e ∧
      IsRepresentableWith (HoldsViaSome @Surjective) e ∧
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj (Limits.pullback σ τ))
        (Y := yoneda.obj T) (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
          (HodgeAtoms.schemeStackMap τ)))) = Limits.pullback.snd σ τ := by
  obtain ⟨e0, ep, eq, -⟩ := schemeStackCartesianComparison τ σ
    (Limits.pullback.fst σ τ) (Limits.pullback.snd σ τ)
    (CategoryTheory.IsPullback.flip
      (CategoryTheory.IsPullback.of_hasPullback σ τ))
  let lift := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (HodgeAtoms.schemeStackMap τ) f
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (HodgeAtoms.schemeStackMap τ)
      (HodgeAtoms.schemeStackMap σ))
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (HodgeAtoms.schemeStackMap τ)
      (HodgeAtoms.schemeStackMap σ)).vcomp π)
    (TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u + 1, u} (HodgeAtoms.schemeStackMap τ) π
      (eqToIso hσ.symm))
  have hliftE : IsRepresentableWith (HoldsViaSome @Etale) lift :=
    twoFiberProduct_rightMap_isRepresentableWith _ π (eqToIso hσ.symm)
      (fun b => inferInstance) (fun b => inferInstance) (fun b => inferInstance) hπE
  have hliftS : IsRepresentableWith (HoldsViaSome @Surjective) lift :=
    twoFiberProduct_rightMap_isRepresentableWith _ π (eqToIso hσ.symm)
      (fun b => inferInstance) (fun b => inferInstance) (fun b => inferInstance) hπS
  have hswapE : IsRepresentableWith (HoldsViaSome @Etale)
      (lift.vcomp (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _)) :=
    isRepresentableWith_comp_of_section _ lift _
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).equivalenceOfIsEquivalence.inv
      (fun b => ⟨inferInstance, inferInstance⟩)
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).equivalenceOfIsEquivalence.counit
      (twoFibreProduct_isGroupoid _ _ inferInstance inferInstance) hliftE
  have hswapS : IsRepresentableWith (HoldsViaSome @Surjective)
      (lift.vcomp (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _)) :=
    isRepresentableWith_comp_of_section _ lift _
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).equivalenceOfIsEquivalence.inv
      (fun b => ⟨inferInstance, inferInstance⟩)
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).equivalenceOfIsEquivalence.counit
      (twoFibreProduct_isGroupoid _ _ inferInstance inferInstance) hliftS
  refine ⟨e0.hom.vcomp (lift.vcomp (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _)),
    IsRepresentableWith.comp_equivalence e0 hswapE,
    IsRepresentableWith.comp_equivalence e0 hswapS, ?_⟩
  apply yoneda.map_injective
  rw [yoneda.map_preimage]
  ext b β
  exact hom_eq (yoneda.obj T) (T := b.unop) ((ep.hom.as.app ⟨b⟩).toNatTrans.app
    (show ULift.{u + 1} (Discrete (b.unop ⟶ Limits.pullback σ τ)) from ⟨⟨β⟩⟩))

/-- A flat map from a stack to a scheme is flat on every étale atlas of the stack. -/
theorem flat_of_isFlatMorphismDMStacks {F : StackInGroupoids.{u}} {L A : Scheme.{u}}
    (f : StackInGroupoids.Hom F (schemeStack L)) (hf : IsFlatMorphismDMStacks f)
    (π : StackInGroupoids.Hom (schemeStack A) F)
    (hπE : IsRepresentableWith (HoldsViaSome @Etale) π)
    (hπS : IsRepresentableWith (HoldsViaSome @Surjective) π)
    (σ : A ⟶ L) (hσ : π.vcomp f = HodgeAtoms.schemeStackMap σ) : Flat σ := by
  obtain ⟨e, heE, heS, he⟩ := exists_atlas_twoFiberProduct f π hπE hπS σ hσ (𝟙 L)
  have h : Flat (Limits.pullback.snd σ (𝟙 L)) :=
    he ▸ hf.flat_of_test_atlas L (HodgeAtoms.schemeStackMap (𝟙 L)) _ e heE heS
  have h₁ : σ = inv (Limits.pullback.fst σ (𝟙 L)) ≫ Limits.pullback.snd σ (𝟙 L) := by
    rw [IsIso.eq_inv_comp, Limits.pullback.condition, Category.comp_id]
  rw [h₁]
  infer_instance

end HodgeAtoms.Stack
