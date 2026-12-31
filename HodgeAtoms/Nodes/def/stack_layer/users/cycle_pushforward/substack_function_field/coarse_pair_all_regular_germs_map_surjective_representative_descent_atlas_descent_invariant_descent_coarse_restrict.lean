module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_atlas_descent_invariant_descent_coarse_restrict_geometric_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_atlas_descent_invariant_descent_coarse_restrict_coarse_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_atlas_descent_invariant_descent_coarse_restrict_comparison_iso
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Coarse initiality pulls back along a representable open immersion of algebraic spaces
over an arbitrary base scheme: `X` is a Deligne--Mumford stack, separated and of finite type
over `B` (no separatedness of `B` is assumed), and `π` is a coarse moduli space of `X` in the
full sense (initiality plus the geometric-point bijection). Then the second projection
`X ×_M A ⟶ A` is initial among morphisms from `X ×_M A` to algebraic spaces. This is the
uniformity of Keel--Mori coarse moduli spaces under flat (here open) base change; the missing
comparison with `coarseInitiality_pullback_open` is exactly the removal of the separated-base
hypothesis, via a local coarse presentation of `X` and compatibility of the categorical
quotient with flat base change. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.atlas_descent.invariant_descent.coarse_restrict"]
theorem coarsePair_allRegularGerms_mapSurjective_representativeDescent_atlasDescent_invariantDescent_coarseRestrict {B : Scheme.{u}}
    {X : StackOver B}
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M A : AlgSpace.{u}} (π : StackInGroupoids.Hom X.X (ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hDM hSep hFT M π)
    (k : A ⟶ M) (hk : (@IsOpenImmersion).presheaf k.hom) :
    ∀ (C : AlgSpace.{u})
      (f : StackInGroupoids.Hom
        (twoFibreProductStack π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom))
        (ofAlgSpace C)),
      ∃! φ : A ⟶ C, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom φ.hom)) f) := by
  intro C f
  -- The pulled-back stack has a coarse moduli space `(M', π')`, and the second
  -- projection induces a bijection on geometric points.
  obtain ⟨M', π', hinit, hgeo'⟩ :=
    coarseRestrict_coarseExists hDM hSep hFT π hπ k hk
  have hsndgeo := coarseRestrict_geometricPoints hDM hSep hFT π hπ k hk
  -- The canonical comparison `A ≃ M'` of coarse candidates.
  obtain ⟨σ, τ, hστ, _hτσ, ⟨mσ⟩, ⟨mτ⟩⟩ :=
    coarseRestrict_comparisonIso hDM hSep hFT π hπ k hk M' π' hinit hgeo' hsndgeo
  -- Factor `f` through `π'`.
  obtain ⟨ψ, ⟨mψ⟩, hψuniq⟩ := hinit C f
  -- Abbreviate the second projection and the stack maps of algebraic-space maps.
  set snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
    (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
      HodgeAtoms.Stack.ofPresheafHom k.hom) with hsnd
  -- Modification for the composite algebraic-space map `σ ≫ ψ`.
  have hcomp : ∀ {P Q R : AlgSpace.{u}} (a : P ⟶ Q) (b : Q ⟶ R),
      (a ≫ b).hom = a.hom ≫ b.hom := fun a b => rfl
  have mcomp : ∀ {P Q R : AlgSpace.{u}} (a : P ⟶ Q) (b : Q ⟶ R),
      Pseudofunctor.StrongTrans.Modification (HodgeAtoms.Stack.ofPresheafHom (a ≫ b).hom)
        ((HodgeAtoms.Stack.ofPresheafHom a.hom).vcomp
          (HodgeAtoms.Stack.ofPresheafHom b.hom)) := by
    intro P Q R a b
    rw [hcomp a b]
    exact (CategoryTheory.Pseudofunctor.ofPresheafMapComp a.hom b.hom).hom.as
  refine ⟨σ ≫ ψ, ?_, ?_⟩
  · -- `snd ≫ (σ ≫ ψ) ≅ f` by whiskering and associativity.
    refine ⟨(Pseudofunctor.StrongTrans.whiskerLeft snd ⟨mcomp σ ψ⟩).as.vcomp
      ((Pseudofunctor.StrongTrans.associator snd
          (HodgeAtoms.Stack.ofPresheafHom σ.hom)
          (HodgeAtoms.Stack.ofPresheafHom ψ.hom)).inv.as.vcomp
        ((Pseudofunctor.StrongTrans.whiskerRight ⟨mσ⟩
            (HodgeAtoms.Stack.ofPresheafHom ψ.hom)).as.vcomp mψ))⟩
  · -- Uniqueness: any other factorisation pushes through `τ` to `ψ` by initiality of `π'`.
    intro φ' ⟨m'⟩
    have hτφ' : τ ≫ φ' = ψ := by
      apply hψuniq
      refine ⟨(Pseudofunctor.StrongTrans.whiskerLeft π' ⟨mcomp τ φ'⟩).as.vcomp
        ((Pseudofunctor.StrongTrans.associator π'
            (HodgeAtoms.Stack.ofPresheafHom τ.hom)
            (HodgeAtoms.Stack.ofPresheafHom φ'.hom)).inv.as.vcomp
          ((Pseudofunctor.StrongTrans.whiskerRight ⟨mτ⟩
              (HodgeAtoms.Stack.ofPresheafHom φ'.hom)).as.vcomp m'))⟩
    calc φ' = σ ≫ (τ ≫ φ') := by rw [← CategoryTheory.Category.assoc, hστ,
          CategoryTheory.Category.id_comp]
      _ = σ ≫ ψ := by rw [hτφ']

end HodgeAtoms.Stack
