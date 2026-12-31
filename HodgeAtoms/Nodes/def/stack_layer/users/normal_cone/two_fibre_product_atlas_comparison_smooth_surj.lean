module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_smooth
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_surjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

/-! # Smooth and surjective atlas comparison for a 2-fibre product -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map from the algebraic space representing the fibre product of two atlas maps to the
2-fibre product of stacks is representable by algebraic spaces with smooth and with surjective
projections, provided both atlas maps have those properties. -/
@[blueprint "def.stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_smooth_surj"]
theorem twoFibreProduct_atlasComparison_smoothSurj
    {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (g : StackInGroupoids.Hom Z Y)
    {U V : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (b : StackInGroupoids.Hom (schemeStack V) Z)
    (haSm : IsRepresentableWith (HoldsViaSome @Smooth) a)
    (haSurj : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hbSm : IsRepresentableWith (HoldsViaSome @Smooth) b)
    (hbSurj : IsRepresentableWith (HoldsViaSome @Surjective) b)
    (R : SpaceRep (a.vcomp f) (b.vcomp g)) :
    let r := R.bicategoricalEquivalence.hom
    let p := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g)
    let q := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g)
    let π₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let π₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    let θ := (α_ r (p ≫ a) f) ≪≫
      Bicategory.whiskerLeftIso r ((α_ p a f) ≪≫
        twoFibreProductComm.{u, u + 1} (a.vcomp f) (b.vcomp g) ≪≫ (α_ q b g).symm) ≪≫
      (α_ r (q ≫ b) g).symm
    ∃ (c : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ (twoFibreProductStack f g).toSchPseudofunctor)
      (e₁ : c ≫ π₁ ≅ r ≫ (p ≫ a)) (e₂ : c ≫ π₂ ≅ r ≫ (q ≫ b)),
      e₁.hom ▷ f ≫ θ.hom = (α_ c π₁ f).hom ≫
        c ◁ (twoFibreProductComm.{u, u + 1} f g).hom ≫ (α_ c π₂ g).inv ≫ e₂.hom ▷ g ∧
      IsRepresentableWith (HoldsViaSome @Smooth) c ∧
        IsRepresentableWith (HoldsViaSome @Surjective) c := by
  dsimp only
  have hUniversal :=
    (twoFibreProduct_universal.{u, u + 1} f g
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space)).1
  let θ := (α_ R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ a) f) ≪≫
    Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom
      ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g)) a f) ≪≫
        twoFibreProductComm.{u, u + 1} (a.vcomp f) (b.vcomp g) ≪≫
          (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g)) b g).symm) ≪≫
    (α_ R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ b) g).symm
  obtain ⟨c, e₁, e₂, hCoherence⟩ := hUniversal
    (R.bicategoricalEquivalence.hom ≫
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ a))
    (R.bicategoricalEquivalence.hom ≫
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ b)) θ
  refine ⟨c, e₁, e₂, hCoherence, ?_⟩
  exact ⟨twoFibreProduct_atlasComparison_smooth f g a b haSm hbSm R c e₁ e₂ hCoherence,
    twoFibreProduct_atlasComparison_surjective f g a b haSm haSurj hbSm hbSurj R c e₁ e₂ hCoherence⟩

end HodgeAtoms.Stack
