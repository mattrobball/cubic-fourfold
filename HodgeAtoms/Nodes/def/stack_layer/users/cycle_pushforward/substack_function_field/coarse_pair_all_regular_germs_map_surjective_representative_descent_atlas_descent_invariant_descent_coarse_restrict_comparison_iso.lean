module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_atlas_descent_invariant_descent_coarse_restrict_comparison_iso_sigma_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_atlas_descent_invariant_descent_coarse_restrict_comparison_iso_sigma_comp_tau

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Comparison of coarse spaces of the pulled-back stack: in the coarse-pair setting over
an arbitrary base scheme `B`, let `(M', π')` be a coarse moduli space of the 2-fibre
product `X ×_M A` (initiality plus the geometric-point bijection) and suppose the second
projection `X ×_M A ⟶ A` also induces a bijection on geometric points. Then the canonical
comparison maps `σ : A ⟶ M'` and `τ : M' ⟶ A` between the two coarse candidates are
mutually inverse isomorphisms of algebraic spaces, compatible with the projections up to
invertible modification. This is the local factorisation step: on an étale-local coarse
presentation of `X` the categorical quotient commutes with the flat (open) base change
`k`, so a morphism out of `X ×_M A` descends to `A` exactly through `M'`; uniqueness of
the induced maps follows from the geometric-point bijections on atlases. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.atlas_descent.invariant_descent.coarse_restrict.comparison_iso"]
theorem coarseRestrict_comparisonIso {B : Scheme.{u}}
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
          HodgeAtoms.Stack.ofPresheafHom k.hom))) :
    ∃ σ : A ⟶ M', ∃ τ : M' ⟶ A,
      σ ≫ τ = 𝟙 A ∧ τ ≫ σ = 𝟙 M' ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom σ.hom)) π') ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (π'.vcomp (HodgeAtoms.Stack.ofPresheafHom τ.hom))
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom))) := by
  -- `τ` is supplied by initiality of `(M', π')` applied to the second projection.
  obtain ⟨τ, ⟨mτ⟩, _hτuniq⟩ := hπ'init A
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
      (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
        HodgeAtoms.Stack.ofPresheafHom k.hom))
  -- `σ` is the descent of `π'` along the second projection.
  obtain ⟨σ, ⟨mσ⟩⟩ := coarseRestrict_comparisonIso_sigmaExists hDM hSep hFT π hπ k hk
    M' π' hπ'init hπ'geo hsndgeo
  have hcomp : ∀ {P Q R : AlgSpace.{u}} (a : P ⟶ Q) (b : Q ⟶ R),
      (a ≫ b).hom = a.hom ≫ b.hom := fun a b => rfl
  have mcomp : ∀ {P Q R : AlgSpace.{u}} (a : P ⟶ Q) (b : Q ⟶ R),
      Pseudofunctor.StrongTrans.Modification (HodgeAtoms.Stack.ofPresheafHom (a ≫ b).hom)
        ((HodgeAtoms.Stack.ofPresheafHom a.hom).vcomp
          (HodgeAtoms.Stack.ofPresheafHom b.hom)) := by
    intro P Q R a b
    rw [hcomp a b]
    exact (CategoryTheory.Pseudofunctor.ofPresheafMapComp a.hom b.hom).hom.as
  -- `τ ≫ σ = 𝟙 M'` by uniqueness in the initiality of `(M', π')` applied to `π'`.
  have hτσ : τ ≫ σ = 𝟙 M' := by
    obtain ⟨φ₀, _hφ₀, hφ₀uniq⟩ := hπ'init M' π'
    have h1 : τ ≫ σ = φ₀ := by
      apply hφ₀uniq
      refine ⟨(Pseudofunctor.StrongTrans.whiskerLeft π' ⟨mcomp τ σ⟩).as.vcomp
        ((Pseudofunctor.StrongTrans.associator π'
            (HodgeAtoms.Stack.ofPresheafHom τ.hom)
            (HodgeAtoms.Stack.ofPresheafHom σ.hom)).inv.as.vcomp
          ((Pseudofunctor.StrongTrans.whiskerRight ⟨mτ⟩
              (HodgeAtoms.Stack.ofPresheafHom σ.hom)).as.vcomp mσ))⟩
    have h2 : (𝟙 M') = φ₀ := by
      apply hφ₀uniq
      have hidhom : ((𝟙 M') : M' ⟶ M').hom = 𝟙 M'.obj := rfl
      refine ⟨?_⟩
      rw [hidhom]
      have hidmod : Pseudofunctor.StrongTrans.Modification
          (HodgeAtoms.Stack.ofPresheafHom (𝟙 M'.obj))
          (𝟙 (ofAlgSpace M').toSchPseudofunctor) :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapId M'.obj).hom.as
      exact (Pseudofunctor.StrongTrans.whiskerLeft π' ⟨hidmod⟩).as.vcomp
        (Pseudofunctor.StrongTrans.rightUnitor π').hom.as
    rw [h1, ← h2]
  have hστ : σ ≫ τ = 𝟙 A :=
    coarseRestrict_comparisonIso_sigmaCompTau hDM hSep hFT π hπ k hk M' π' hπ'init
      hπ'geo hsndgeo σ τ ⟨mσ⟩ ⟨mτ⟩
  exact ⟨σ, τ, hστ, hτσ, ⟨mσ⟩, ⟨mτ⟩⟩

end HodgeAtoms.Stack
