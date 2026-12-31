module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_fibre_product_atlas_comparison_rep
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_pullback
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

/-! # The atlas of a 2-fibre product of stacks -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `a : h_U ⟶ X` and `b : h_V ⟶ Z` be étale surjective, and let the algebraic space `R`
represent `h_U ×_Y h_V`. The map `R ⟶ X ×_Y Z` induced by `a` and `b` is representable by
algebraic spaces with étale and with surjective projections. -/
@[blueprint "dm_fibre_product_atlas_comparison"]
theorem twoFibreProduct_atlasComparison
    {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Z Y)
    {U V : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (b : StackInGroupoids.Hom (schemeStack V) Z)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hbE : IsRepresentableWith (HoldsViaSome @Etale) b)
    (hbS : IsRepresentableWith (HoldsViaSome @Surjective) b)
    (R : SpaceRep (a.vcomp f) (b.vcomp g)) :
    ∃ c : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g,
      Nonempty (c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅
        R.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ a) ∧
      Nonempty (c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅
        R.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ b) ∧
      IsRepresentableWith (HoldsViaSome @Etale) c ∧
      IsRepresentableWith (HoldsViaSome @Surjective) c := by
  obtain ⟨c, hA, hB, hrep⟩ := twoFibreProduct_atlasComparison_rep f g a b R
  have hR : IsGroupoidValued (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) := fun T => inferInstance
  have hXZ : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f g) := (twoFibreProductStack f g).isGroupoid
  have key : ∀ (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      [P.IsStableUnderComposition], IsRepresentableWith (HoldsViaSome P) a →
      IsRepresentableWith (HoldsViaSome P) b → IsRepresentableWith (HoldsViaSome P) c := by
    intro P _ _ ha hb
    refine ⟨hR, hXZ, fun T t => ?_⟩
    obtain ⟨R₁, h₁⟩ := ha.2.2 T (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)
    obtain ⟨R₂, h₂⟩ := hb.2.2 T (t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)
    obtain ⟨S, p₁, p₂, hpb, hS⟩ := hrep T t R₁ R₂
    exact ⟨S, hS ▸ holdsViaSome_of_isPullback hpb h₁ h₂⟩
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  exact ⟨c, hA, hB, key @Etale haE hbE, key @Surjective haS hbS⟩

end HodgeAtoms.Stack
