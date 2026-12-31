module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion


public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The over-`B` setup for the descent step `coarseRestrict_comparisonIso_sigmaExists`:
in the coarse-pair setting, coarse universality of `π` gives the structure map
`q : M ⟶ B` and `π` over `B`, the map `k` is over `B`, and coarse universality of
`π'` (its initiality) gives the structure map `q' : M' ⟶ B` and `π'` over `B` from
the 2-fibre product over `B` of `π` and `k`. This is the first step of the proof of
`coarseRestrict_comparisonIso_sigmaExists`, which then works over `B` throughout. -/
@[blueprint "coarse_restrict_sigma_setup_over_base"]
theorem coarseRestrict_sigmaExists_setup_overBase {B : Scheme.{u}}
    {X : StackOver B}
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M A : AlgSpace.{u}} (π : StackInGroupoids.Hom X.X (ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hDM hSep hFT M π)
    (k : A ⟶ M) (_hk : (@IsOpenImmersion).presheaf k.hom)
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
        (π'.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) g)) :
    ∃ (q : M ⟶ AlgSpace.ofScheme.obj B)
      (πOver : StackOver.Hom X (StackOver.ofAlgSpace (Over.mk q)))
      (kOver : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (k ≫ q)))
        (StackOver.ofAlgSpace (Over.mk q)))
      (q' : M' ⟶ AlgSpace.ofScheme.obj B)
      (π'Over : StackOver.Hom (StackOver.twoFibreProduct πOver kOver)
        (StackOver.ofAlgSpace (Over.mk q'))),
      πOver.left = π ∧
        kOver.left = HodgeAtoms.Stack.ofPresheafHom k.hom ∧
        HEq π'Over.left π' := by
  classical
  have pt_ofPresheafHom : ∀ {F G : SchemePresheaf.{u}} (α : F ⟶ G) (W : Scheme.{u})
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨op W⟩),
      pt G (((HodgeAtoms.Stack.ofPresheafHom α).app ⟨op W⟩).toFunctor.obj x) =
        α.app (op W) (pt F x) := fun _ _ _ => rfl
  -- The structure map `q : M ⟶ B` from initiality of `π` applied to `X ⟶ B`.
  obtain ⟨q, hqmod, -⟩ := hπ.1 (AlgSpace.ofScheme.obj B) X.toBase
  let πOver : StackOver.Hom X (StackOver.ofAlgSpace (Over.mk q)) :=
    StackOver.Hom.mk' π (by
      intro T x
      obtain ⟨m⟩ := hqmod
      have h := hom_eq (yoneda.obj B) ((m.app ⟨op T⟩).toNatTrans.app x)
      exact (pt_ofPresheafHom q.hom T _).trans h)
  let kOver : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (k ≫ q)))
      (StackOver.ofAlgSpace (Over.mk q)) :=
    StackOver.Hom.mk' (HodgeAtoms.Stack.ofPresheafHom k.hom) (by
      intro T x
      exact (pt_ofPresheafHom q.hom T
        (((HodgeAtoms.Stack.ofPresheafHom k.hom).app ⟨op T⟩).toFunctor.obj x)).trans
        ((congrArg (q.hom.app (op T)) (pt_ofPresheafHom k.hom T x)).trans
          (pt_ofPresheafHom (k ≫ q).hom T x).symm))
  -- The structure map `q' : M' ⟶ B` from initiality of `π'` applied to the pulled-back
  -- stack's structure map to `B` (first projection followed by `X ⟶ B`).
  obtain ⟨q', hq'mod, -⟩ := hπ'init (AlgSpace.ofScheme.obj B)
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π
      (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
        HodgeAtoms.Stack.ofPresheafHom k.hom)).vcomp X.toBase)
  have hπ'def : (StackOver.twoFibreProduct πOver kOver).X =
      twoFibreProductStack π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom) := rfl
  have hπ'def2 : (StackOver.ofAlgSpace (Over.mk q')).X = ofAlgSpace M' := rfl
  have hπ'type : StackInGroupoids.Hom (StackOver.twoFibreProduct πOver kOver).X
        (StackOver.ofAlgSpace (Over.mk q')).X =
      StackInGroupoids.Hom (twoFibreProductStack π
        (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
          HodgeAtoms.Stack.ofPresheafHom k.hom)) (ofAlgSpace M') := rfl
  let π'Over : StackOver.Hom (StackOver.twoFibreProduct πOver kOver)
      (StackOver.ofAlgSpace (Over.mk q')) :=
    StackOver.Hom.mk' (cast hπ'type.symm π') (by
      intro T x
      obtain ⟨m⟩ := hq'mod
      have h := hom_eq (yoneda.obj B) ((m.app ⟨op T⟩).toNatTrans.app x)
      change pt (yoneda.obj B) (((HodgeAtoms.Stack.ofPresheafHom q'.hom).app
          (.mk (op T))).toFunctor.obj ((π'.app (.mk (op T))).toFunctor.obj x)) =
        pt (yoneda.obj B) (((StackOver.twoFibreProduct πOver kOver).toBase.app
          (.mk (op T))).toFunctor.obj x)
      exact (pt_ofPresheafHom q'.hom T _).trans h)
  exact ⟨q, πOver, kOver, q', π'Over, rfl, rfl,
    by show HEq (cast hπ'type.symm π') π'; exact cast_heq _ _⟩

end HodgeAtoms.Stack
