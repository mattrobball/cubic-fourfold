module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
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
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The pulled-back presentation `P → W'` inherits finiteness, flatness, local finite
presentation and surjectivity from `v : V → W` by base change along the 2-cartesian square. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_presentation_properties"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_presentationProperties
    (W : StackInGroupoids.{u})
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (W' : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom W' W)
    (P : Scheme.{u}) (pV : P ⟶ V) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hP : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) pW'
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) fst v) :
    IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := W'.toSchPseudofunctor) pW' := by
  obtain ⟨cell, hcell⟩ := hP.exists_lift_isEquivalence
  let e : StackInGroupoids.Hom (schemeStack P) (twoFibreProductStack fst v) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} fst v pW'
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) cell
  let f : StackInGroupoids.Hom (twoFibreProductStack fst v) W' :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fst v
  have he : e.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).2 (fun b => hcell (op b))
  have hf : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e' : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e'.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) f :=
    twoFiberProductFst_isRepresentableWith_gen fst v W'.isGroupoid hv.1 hv
  have hcomp := IsRepresentableWith.precomp_fiberwiseEquiv e he f hf
  exact isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.liftCompFst fst v pW'
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) cell) hcomp

end HodgeAtoms.Stack
