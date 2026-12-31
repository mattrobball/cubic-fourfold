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

/-- The presentation `V0 → W0` inherits representability by schemes and finiteness, flatness,
local finite presentation and surjectivity from `P → W'` by base change along the 2-cartesian
square. No hypothesis on `V0 → P` beyond being a leg of that square is needed. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_presentation"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack_presentation
    (W' : StackInGroupoids.{u})
    (P : Scheme.{u}) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hpW' : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := W'.toSchPseudofunctor) pW')
    (V0 : Scheme.{u}) (o : V0 ⟶ P)
    (W0 : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W0 W')
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) π0
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) ι pW') :
    IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0 := by
  obtain ⟨cell, hcell⟩ := hcart.exists_lift_isEquivalence
  let e : StackInGroupoids.Hom (schemeStack V0) (twoFibreProductStack ι pW') :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ι pW'
      π0 (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) cell
  let f : StackInGroupoids.Hom (twoFibreProductStack ι pW') W0 :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ι pW'
  have he : e.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).2 (fun b => hcell (op b))
  have hf : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e' : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e'.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) f :=
    twoFiberProductFst_isRepresentableWith_gen ι pW' W0.isGroupoid hpW'.1 hpW'
  have hcomp := IsRepresentableWith.precomp_fiberwiseEquiv e he f hf
  exact isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.liftCompFst ι pW' π0
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) cell) hcomp

end HodgeAtoms.Stack
