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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_etale_descent
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The existence part of the upgrade from affine targets to algebraic-space targets in
Stacks Project, Tag 0DUR. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_exists"]
theorem wellNighAffine_coarse_among_spaces_exists (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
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
    ∃ d : AlgSpace.ofScheme.obj U ⟶ A,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h) := by
  obtain ⟨I, B, e, d, hB, hEt, hCover, hOverlap, hFactor⟩ :=
    wellNighAffine_coarse_among_spaces_local_factorization
      W hW V hV v hv U w q hU hq hmod haff A h
  exact wellNighAffine_coarse_among_spaces_etale_descent W U w A h I B e d
    hEt hCover hOverlap hFactor

end HodgeAtoms.Stack
