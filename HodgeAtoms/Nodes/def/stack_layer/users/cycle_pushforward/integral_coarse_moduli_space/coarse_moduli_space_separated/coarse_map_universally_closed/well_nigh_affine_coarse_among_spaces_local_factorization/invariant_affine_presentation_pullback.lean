module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_pullback_presheaf_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_pullback_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_pullback_paste

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The pullback of a finite flat presentation along the base change of an etale chart of an algebraic space is a scheme. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_presentation_pullback"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_presentationPullback
    (W : StackInGroupoids.{u})
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (VA : Scheme.{u}) (hVA : IsAffine VA)
    (a : yoneda.obj VA ⟶ A.obj)
    (hAet : (MorphismProperty.presheaf (@Etale) a))
    (hAsep : (MorphismProperty.presheaf (@IsSeparated) a))
    (W' : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom W' W)
    (snd : StackInGroupoids.Hom W' (schemeStack VA))
    (comm : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom a)) (fst.vcomp h)))
    (hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd h
      (HodgeAtoms.Stack.ofPresheafHom a)) :
    ∃ (P : Scheme.{u}) (pV : P ⟶ V) (pW' : StackInGroupoids.Hom (schemeStack P) W'),
      HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) pW'
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) fst v := by
  classical
  obtain ⟨P, pV, pVA, heq, hpt0⟩ := presentationPullbackPresheafScheme A
    (homOfStrongTrans (v.vcomp h)) a
  obtain ⟨l, hl1, hl2⟩ := presentationPullbackLift W W' V VA P v A h a fst snd hCart
    pV pVA heq
  refine ⟨P, pV, l, ?_⟩
  apply presentationPullbackPaste W W' V VA P v A h a fst snd hCart pV pVA _ l hl1 hl2
  intro T x y hxy
  exact hpt0 T x y hxy

end HodgeAtoms.Stack
