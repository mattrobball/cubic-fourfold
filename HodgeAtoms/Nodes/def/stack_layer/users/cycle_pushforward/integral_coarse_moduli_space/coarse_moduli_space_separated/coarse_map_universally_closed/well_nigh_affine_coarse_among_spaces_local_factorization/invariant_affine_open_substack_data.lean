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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q_v0
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.cartesian
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The open substack `W0` of `W'` cut out by the saturated affine open `V0` of `P`, with the
morphism `V0 → W0`, forming a 2-cartesian square over `P → W'`, together with its defining
factorisation properties: every object of `W0` has all of its lifts to `P` factoring through
`V0`, and every object of `W'` all of whose lifts to `P` factor through `V0` comes from `W0`. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_data"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstackData
    (W' : StackInGroupoids.{u}) (hW' : IsAlgebraicStack W')
    (P : Scheme.{u}) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hpW' : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := W'.toSchPseudofunctor) pW')
    (V0 : Scheme.{u}) (o : V0 ⟶ P) (ho : AlgebraicGeometry.IsOpenImmersion o)
    (hV0 : IsAffine V0)
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp pW').app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp pW').app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ V0, w ≫ o = u₁) ↔ ∃ w : T ⟶ V0, w ≫ o = u₂)) :
    ∃ (W0 : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W0 W')
      (π0 : StackInGroupoids.Hom (schemeStack V0) W0),
      HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) π0
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) ι pW' ∧
        (∀ (T : Scheme.{u}) (y : W0.toSchPseudofunctor.obj ⟨op T⟩)
          (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ P),
          Nonempty (((ι.app ⟨op S⟩).toFunctor.obj
              ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
              ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
          ∃ w : S ⟶ V0, w ≫ o = u) ∧
        (∀ (T : Scheme.{u}) (x : W'.toSchPseudofunctor.obj ⟨op T⟩),
          (∀ (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ P),
            Nonempty (((W'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
                ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
            ∃ w : S ⟶ V0, w ≫ o = u) →
          ∃ y : W0.toSchPseudofunctor.obj ⟨op T⟩,
            Nonempty (((ι.app ⟨op T⟩).toFunctor.obj y) ≅ x)) := by
  haveI : (invariantAffineOpenQ W' P pW' V0 o).IsClosedUnderMapObj :=
    invariantAffineOpenQ_isClosedUnderMapObj W' P pW' V0 o
  have hStack := invariantAffineOpenQ_fullsubcategory_isStack W' P pW' V0 o ho
  have hV0 : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y : (schemeStack V0).toSchPseudofunctor.obj a),
      (invariantAffineOpenQ W' P pW' V0 o).prop a
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW').app a).toFunctor.obj y) :=
    fun a y => invariantAffineOpenQ_of_v0 W' P pW' V0 o hsat a y
  refine ⟨⟨(invariantAffineOpenQ W' P pW' V0 o).fullsubcategory,
      objectProperty_fullsubcategory_isGroupoid W' (invariantAffineOpenQ W' P pW' V0 o),
      hStack⟩,
    (invariantAffineOpenQ W' P pW' V0 o).ι,
    HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift (G := schemeStack V0)
      (invariantAffineOpenQ W' P pW' V0 o) hStack
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0, ?_, ?_, ?_⟩
  · haveI : AlgebraicGeometry.IsOpenImmersion o := ho
    haveI : Mono o := AlgebraicGeometry.IsOpenImmersion.mono o
    exact invariantAffineOpenSubstackData_cartesian W' P pW' V0 o hStack hV0
  · intro T y S g u hIso
    have h2 : Nonempty (((W'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y.obj) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) := hIso
    exact (invariantAffineOpenQ_prop.mp y.property) S g u h2
  · intro T x hx
    exact ⟨⟨x, invariantAffineOpenQ_prop.mpr hx⟩, ⟨Iso.refl _⟩⟩

end HodgeAtoms.Stack
