module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_unique
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

/-!
# Upgrade of the affine moduli space to all algebraic spaces

Stacks Project, Lemma 106.13.6 (Tag 0DUR): if `w : W ⟶ h_U` is the affine categorical
moduli space of a well-nigh affine algebraic stack, then it is initial among morphisms from
`W` to arbitrary algebraic spaces, not only affine schemes. The argument uses uniqueness
via the equalizer of two candidate factorizations (itself affine, by a universal
homeomorphism) and existence étale-locally on `U`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- If `w : W ⟶ h_U` is initial among morphisms from a well-nigh affine algebraic stack `W`
to affine schemes, then it is initial among morphisms from `W` to all algebraic spaces
(Stacks Project, Tag 0DUR). -/
@[blueprint "well_nigh_affine_coarse_among_spaces"]
theorem wellNighAffine_coarse_among_spaces (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)) :
    ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h) := by
  have hv' : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v := by
    refine ⟨(schemeStack V).isGroupoid, W.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, hp⟩ := hv T t
    exact ⟨R, Z, e, p, hp⟩
  obtain ⟨d, hd⟩ := wellNighAffine_coarse_among_spaces_exists
    W hW V hV v hv' U w q hU hq hmod haff A h
  refine ⟨d, hd, ?_⟩
  intro d' hd'
  exact wellNighAffine_coarse_among_spaces_unique
    W hW V hV v ⟨(schemeStack V).isGroupoid, W.isGroupoid, fun T t => by
      obtain ⟨R, Z, e, p, he, hp⟩ := hv T t
      exact ⟨R, Z, e, p, he, hp⟩⟩ U w q hU hq hmod haff A h d d' hd hd'

end HodgeAtoms.Stack
