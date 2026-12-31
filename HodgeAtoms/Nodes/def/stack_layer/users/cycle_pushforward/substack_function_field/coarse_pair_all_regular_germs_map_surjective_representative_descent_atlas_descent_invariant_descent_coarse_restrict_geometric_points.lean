module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Geometric points of the pulled-back stack: in the coarse-pair setting over an
arbitrary base scheme `B` (no separatedness of `B`), with `π` a coarse moduli space of
the separated finite-type Deligne--Mumford stack `X` and `k : A ⟶ M` a representable
open immersion of algebraic spaces, the second projection
`X ×_M A ⟶ A` induces a bijection on geometric points, because a geometric point of `A`
determines its image in `M`, hence by the bijection for `π` a unique geometric point of
`X` above it, and the two points assemble in the 2-fibre product. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.atlas_descent.invariant_descent.coarse_restrict.geometric_points"]
theorem coarseRestrict_geometricPoints {B : Scheme.{u}}
    {X : StackOver B}
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M A : AlgSpace.{u}} (π : StackInGroupoids.Hom X.X (ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hDM hSep hFT M π)
    (k : A ⟶ M) (hk : (@IsOpenImmersion).presheaf k.hom) :
    IsGeometricPointBijection
      (twoFibreProductStack π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom))
      A
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom)) := by
  have hgeo : IsGeometricPointBijection X.X M π := hπ.2
  apply IsGeometricPointBijection.of_obj
  · intro K _ _ a
    let aObj : (ofAlgSpace A).toSchPseudofunctor.obj (.mk (op (Spec (.of K)))) :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op (Spec (.of K)))).symm a
    obtain ⟨x, hx⟩ := hgeo.exists_obj K
      (pt M.obj (((show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
        HodgeAtoms.Stack.ofPresheafHom k.hom).app ⟨op (Spec (.of K))⟩).toFunctor.obj aObj))
    have hEq : (π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x =
        ((show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom).app ⟨op (Spec (.of K))⟩).toFunctor.obj aObj :=
      pt_injective hx
    refine ⟨⟨x, aObj, eqToIso hEq⟩, ?_⟩
    exact Equiv.apply_symm_apply _ a
  · intro K _ _ x₁ x₂ heq
    have hsnd : x₁.snd = x₂.snd := pt_injective heq
    have hπeq : pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁.fst) =
        pt M.obj ((π.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂.fst) :=
      (hom_eq M.obj x₁.iso.hom).trans
        ((congrArg (fun s => pt M.obj
          (((show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom).app ⟨op (Spec (.of K))⟩).toFunctor.obj s))
          hsnd).trans (hom_eq M.obj x₂.iso.hom).symm)
    obtain ⟨e₁⟩ := hgeo.nonempty_iso_obj K hπeq
    exact ⟨CategoryTheory.Limits.CategoricalPullback.mkIso e₁ (eqToIso hsnd)
      (Subsingleton.elim _ _)⟩

end HodgeAtoms.Stack
