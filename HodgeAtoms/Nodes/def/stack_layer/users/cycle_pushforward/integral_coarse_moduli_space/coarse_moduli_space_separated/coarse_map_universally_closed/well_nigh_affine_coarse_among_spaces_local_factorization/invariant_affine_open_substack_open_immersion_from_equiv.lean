module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Packaging: if every pullback of a morphism of stacks in groupoids along a scheme-valued
point is fibrewise equivalent to the stack of an open subscheme, compatibly with the projection
to the test scheme, then the morphism is representable by schemes and an open immersion. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_open_immersion_from_equiv"]
theorem isRepresentableWith_openImmersion_of_pullbackEquiv
    {V Y : StackInGroupoids.{u}} (j : StackInGroupoids.Hom V Y)
    (h : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y),
      ∃ (U : Scheme.{u}) (ιU : U ⟶ T)
        (φ : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack j t)),
        AlgebraicGeometry.IsOpenImmersion ιU ∧ φ.IsFiberwiseEquiv ∧
        Nonempty
          ((show (schemeStack U).toSchPseudofunctor ⟶
              (schemeStack T).toSchPseudofunctor from
              φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)) ≅
            (show (schemeStack U).toSchPseudofunctor ⟶
              (schemeStack T).toSchPseudofunctor from
              HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU)))) :
    IsRepresentableWith
      (fun Y' T (r : Y' ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y') (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p)
      (F := V.toSchPseudofunctor) (G := Y.toSchPseudofunctor) j := by
  refine ⟨fun T => V.isGroupoid T, fun T => Y.isGroupoid T, fun T t => ?_⟩
  obtain ⟨U, ιU, φ, hιU, hφ, ⟨hiso⟩⟩ := h T t
  let R : SpaceRep j t :=
    { space := yoneda.obj U
      isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj U
      equiv := fun b => (φ.app ⟨b⟩).toFunctor
      isEquivalence := fun b =>
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff φ).1 hφ b.unop
      naturality := fun u => Cat.Hom.toNatIso (φ.naturality u.toLoc) }
  refine ⟨R, U, Iso.refl _, ιU, ?_, hιU⟩
  have hbase : R.toBase = yoneda.map ιU := by
    ext b x
    have hgen : ∀ {a b' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj b))} (f : a ⟶ b'),
        a = b' := by
      intro a b' f
      cases a with | up a => cases b' with | up b' =>
      cases a with | mk a => cases b' with | mk b' =>
      cases f with | mk f => cases f; rfl
    have hobj := hgen
      ((Pseudofunctor.StrongTrans.isoApp hiso ⟨b⟩).hom.toNatTrans.app (ULift.up (Discrete.mk x)))
    exact congrArg (pt (yoneda.obj T)) hobj
  rw [Iso.refl_hom, Category.id_comp]
  exact hbase

end HodgeAtoms.Stack
