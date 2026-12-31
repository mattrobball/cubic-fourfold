module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q_v0
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.cartesian
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The open substack `W` of `W0` cut out by the saturated open `U` of the atlas `a0`, with
the morphism `a : h_U ⟶ W`: the square is 2-cartesian, every object of `W` has all of its
lifts to `U0` factoring through `o`, every object of `W0` all of whose lifts factor through
`o` comes from `W`, and the inclusion is fully faithful on fibres. -/
@[blueprint "finite_inertia_slice_open_substack_data"]
theorem finiteInertia_sliceOpenSubstackData (W0 : StackInGroupoids.{u})
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (U : Scheme.{u}) (o : U ⟶ U0) (ho : AlgebraicGeometry.IsOpenImmersion o)
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ U0),
      Nonempty ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ U, w ≫ o = u₁) ↔ ∃ w : T ⟶ U, w ≫ o = u₂)) :
    ∃ (W : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W W0)
      (a : StackInGroupoids.Hom (schemeStack U) W),
      HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack U0) a
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) ι a0 ∧
        (∀ (T : Scheme.{u}) (w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
          Nonempty (((ι.app ⟨op T⟩).toFunctor.obj
              ((a.app ⟨op T⟩).toFunctor.obj w)) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
              ⟨op T⟩).toFunctor.obj w)) ∧
        (∀ (T : Scheme.{u}) (y : W.toSchPseudofunctor.obj ⟨op T⟩)
          (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
          Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
              ((ι.app ⟨op T⟩).toFunctor.obj y)) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
              ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
          ∃ w : S ⟶ U, w ≫ o = u) ∧
        (∀ (T : Scheme.{u}) (x : W0.toSchPseudofunctor.obj ⟨op T⟩),
          (∀ (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
            Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
                ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
            ∃ w : S ⟶ U, w ≫ o = u) →
          ∃ y : W.toSchPseudofunctor.obj ⟨op T⟩,
            Nonempty (((ι.app ⟨op T⟩).toFunctor.obj y) ≅ x)) ∧
        (∀ T : Scheme.{u}, Nonempty (((ι.app ⟨op T⟩).toFunctor).FullyFaithful)) := by
  haveI : (invariantAffineOpenQ W0 U0 a0 U o).IsClosedUnderMapObj :=
    invariantAffineOpenQ_isClosedUnderMapObj W0 U0 a0 U o
  have hStack := invariantAffineOpenQ_fullsubcategory_isStack W0 U0 a0 U o ho
  have hV0 : ∀ (a' : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y : (schemeStack U).toSchPseudofunctor.obj a'),
      (invariantAffineOpenQ W0 U0 a0 U o).prop a'
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app a').toFunctor.obj y) :=
    fun a' y => invariantAffineOpenQ_of_v0 W0 U0 a0 U o hsat a' y
  refine ⟨⟨(invariantAffineOpenQ W0 U0 a0 U o).fullsubcategory,
      objectProperty_fullsubcategory_isGroupoid W0 (invariantAffineOpenQ W0 U0 a0 U o),
      hStack⟩,
    (invariantAffineOpenQ W0 U0 a0 U o).ι,
    HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift (G := schemeStack U)
      (invariantAffineOpenQ W0 U0 a0 U o) hStack
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0) hV0, ?_, ?_, ?_, ?_, ?_⟩
  · haveI : AlgebraicGeometry.IsOpenImmersion o := ho
    haveI : Mono o := AlgebraicGeometry.IsOpenImmersion.mono o
    exact invariantAffineOpenSubstackData_cartesian W0 U0 a0 U o hStack hV0
  · intro T w
    exact ⟨Iso.refl _⟩
  · intro T y S g u hIso
    have h2 : Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y.obj) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) := hIso
    exact (invariantAffineOpenQ_prop.mp y.property) S g u h2
  · intro T x hx
    exact ⟨⟨x, invariantAffineOpenQ_prop.mpr hx⟩, ⟨Iso.refl _⟩⟩
  · intro T
    exact ⟨((invariantAffineOpenQ W0 U0 a0 U o).prop ⟨op T⟩).fullyFaithfulι⟩

end HodgeAtoms.Stack
