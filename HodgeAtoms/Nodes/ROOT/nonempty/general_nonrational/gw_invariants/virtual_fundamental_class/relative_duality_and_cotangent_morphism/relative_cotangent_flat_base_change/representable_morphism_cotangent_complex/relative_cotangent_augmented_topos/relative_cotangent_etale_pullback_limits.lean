module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.binary_product_preservation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.pullback_preservation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- The sheaf-valued Čech pullback functor preserves binary products and pullbacks, because at
each object `U` of the total site its evaluation is naturally isomorphic to evaluating the
section-pair functor of the augmentation at `U`'s simplicial degree. -/
@[blueprint "relative_cotangent_etale_pullback_limits"]
theorem relativeCechEtalePullbackFunctor_preservesLimits (hX : IsDeligneMumford X) :
    PreservesLimitsOfShape (Discrete WalkingPair)
      (relativeCechEtalePullbackFunctor hS f hf a hX) ∧
    PreservesLimitsOfShape WalkingCospan
      (relativeCechEtalePullbackFunctor hS f hf a hX) := by
  let D := strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1}
      (C := AlgebraicGeometry.Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  let K := SimplicialSpaceEtaleSite.topology D
  let uFunc := relativeCechEtalePullbackFunctor hS f hf a hX
  let evalIso (U : (SimplicialSpaceEtaleSite D)ᵒᵖ) :
      uFunc ⋙ sheafToPresheaf K (Type (u + 1)) ⋙
          (evaluation (SimplicialSpaceEtaleSite D)ᵒᵖ (Type (u + 1))).obj U ≅
        sectionPairFunctor (relativeCechSourceAugmentation hS f hf a U.unop.obj.right) hX
            (algebraicSpace_isDeligneMumford (D.obj U.unop.obj.right)) ⋙
          sheafToPresheaf
            (etaleTopology (ofAlgSpace (D.obj U.unop.obj.right)).toSchPseudofunctor)
            (Type (u + 1)) ⋙
          (evaluation _ (Type (u + 1))).obj
            (op (⟨U.unop.obj.left,
              HodgeAtoms.Stack.ofPresheafHom U.unop.obj.hom.hom,
              (isEtaleSpaceHom_iff _).1 U.unop.property⟩ :
              AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj U.unop.obj.right)).toSchPseudofunctor)) :=
    NatIso.ofComponents
      (fun V =>
        { hom := TypeCat.ofHom (fun p => ⟨p.1, p.2.symm⟩)
          inv := TypeCat.ofHom (fun q => ⟨q.1, q.2.symm⟩)
          hom_inv_id := by ext ⟨φ, e⟩; rfl
          inv_hom_id := by ext ⟨φ, e⟩; rfl })
      (fun {V W} k => by ext p; rfl)
  have hpres : ∀ (J₀ : Type) [Category.{0} J₀],
      (∀ (n : SemiSimplexCategoryᵒᵖ),
        PreservesLimitsOfShape J₀
          (sectionPairFunctor (relativeCechSourceAugmentation hS f hf a n) hX
            (algebraicSpace_isDeligneMumford (D.obj n)))) →
      PreservesLimitsOfShape J₀ uFunc := by
    intro J₀ _ hJ₀
    refine ⟨fun {F} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
    apply isLimitOfReflects (sheafToPresheaf K (Type (u + 1)))
    refine evaluationJointlyReflectsLimits _ (fun U => ?_)
    haveI : PreservesLimitsOfShape J₀
        (sectionPairFunctor (relativeCechSourceAugmentation hS f hf a U.unop.obj.right) hX
          (algebraicSpace_isDeligneMumford (D.obj U.unop.obj.right))) :=
      hJ₀ U.unop.obj.right
    haveI : PreservesLimitsOfShape J₀
        (uFunc ⋙ sheafToPresheaf K (Type (u + 1)) ⋙
          (evaluation (SimplicialSpaceEtaleSite D)ᵒᵖ (Type (u + 1))).obj U) :=
      preservesLimitsOfShape_of_natIso (evalIso U).symm
    exact isLimitOfPreserves
      (uFunc ⋙ sheafToPresheaf K (Type (u + 1)) ⋙
        (evaluation (SimplicialSpaceEtaleSite D)ᵒᵖ (Type (u + 1))).obj U) hc
  exact ⟨hpres (Discrete WalkingPair) (fun n =>
      sectionPairFunctor_preservesBinaryProducts _ hX _),
    hpres WalkingCospan (fun n =>
      sectionPairFunctor_preservesPullbacks _ hX _)⟩

end HodgeAtoms.Stack
