module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_atlas_descent_invariant_descent_coarse_restrict_comparison_iso_sigma_comp_tau_snd_epi_self

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The comparison maps are inverse in the `A` direction: in the coarse-pair
setting of `coarseRestrict_comparisonIso`, given morphisms `σ : A ⟶ M'` and
`τ : M' ⟶ A` of algebraic spaces with the second projection followed by `σ`
isomorphic to `π'` and `π'` followed by `τ` isomorphic to the second projection
(by invertible modifications), the composite `σ ≫ τ` is the identity of `A`.
Indeed a morphism out of `A` is determined by its composite with the second
projection, which is étale-locally surjective on points, so `σ ≫ τ`, whose
composite with the second projection is isomorphic to the second projection
itself, is the identity. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.atlas_descent.invariant_descent.coarse_restrict.comparison_iso.sigma_comp_tau"]
theorem coarseRestrict_comparisonIso_sigmaCompTau
{B : Scheme.{u}}
    {X : StackOver B}
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M A : AlgSpace.{u}} (π : StackInGroupoids.Hom X.X (ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hDM hSep hFT M π)
    (k : A ⟶ M) (hk : (@IsOpenImmersion).presheaf k.hom)
    (M' : AlgSpace.{u})
    (π' : StackInGroupoids.Hom
      (twoFibreProductStack π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom))
      (ofAlgSpace M'))
    (hπ'init : ∀ (C : AlgSpace.{u})
      (g : StackInGroupoids.Hom
        (twoFibreProductStack π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom))
        (ofAlgSpace C)),
      ∃! φ : M' ⟶ C, Nonempty (Pseudofunctor.StrongTrans.Modification
        (π'.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) g))
    (hπ'geo : IsGeometricPointBijection
      (twoFibreProductStack π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom))
      M' π')
    (hsndgeo : IsGeometricPointBijection
      (twoFibreProductStack π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom))
      A
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom)))
    (σ : A ⟶ M') (τ : M' ⟶ A)
    (mσ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom))).vcomp
        (HodgeAtoms.Stack.ofPresheafHom σ.hom)) π'))
    (mτ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π'.vcomp (HodgeAtoms.Stack.ofPresheafHom τ.hom))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom)))) :
    σ ≫ τ = 𝟙 A := by
  obtain ⟨mσ'⟩ := mσ
  obtain ⟨mτ'⟩ := mτ
  have hcomp : ∀ {P Q R : AlgSpace.{u}} (a : P ⟶ Q) (b : Q ⟶ R),
      (a ≫ b).hom = a.hom ≫ b.hom := fun _ _ => rfl
  have mcomp : ∀ {P Q R : AlgSpace.{u}} (a : P ⟶ Q) (b : Q ⟶ R),
      Pseudofunctor.StrongTrans.Modification
        (HodgeAtoms.Stack.ofPresheafHom (a ≫ b).hom)
        ((HodgeAtoms.Stack.ofPresheafHom a.hom).vcomp
          (HodgeAtoms.Stack.ofPresheafHom b.hom)) := by
    intro P Q R a b
    rw [hcomp a b]
    exact (CategoryTheory.Pseudofunctor.ofPresheafMapComp a.hom b.hom).hom.as
  have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (σ ≫ τ).hom))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom))) := by
    refine ⟨(Pseudofunctor.StrongTrans.whiskerLeft
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom))
        ⟨mcomp σ τ⟩).as.vcomp
      ((Pseudofunctor.StrongTrans.associator
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
            (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
              HodgeAtoms.Stack.ofPresheafHom k.hom))
          (HodgeAtoms.Stack.ofPresheafHom σ.hom)
          (HodgeAtoms.Stack.ofPresheafHom τ.hom)).inv.as.vcomp
        ((Pseudofunctor.StrongTrans.whiskerRight ⟨mσ'⟩
            (HodgeAtoms.Stack.ofPresheafHom τ.hom)).as.vcomp mτ'))⟩
  exact coarseRestrict_comparisonIso_sigmaCompTau_sndEpiSelf hDM hSep hFT π hπ k hk
    (σ ≫ τ) hmod

end HodgeAtoms.Stack
