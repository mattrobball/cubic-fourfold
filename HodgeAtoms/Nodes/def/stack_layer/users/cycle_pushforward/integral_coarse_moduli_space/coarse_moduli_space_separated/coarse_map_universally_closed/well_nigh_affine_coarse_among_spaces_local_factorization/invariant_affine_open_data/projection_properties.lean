module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_data.projection_paste
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_data.projection_presheaf_pullback
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.MorphismProperty.Limits
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The projection `pV : P ⟶ V` of the pulled-back presentation is a base change of the
separated etale chart `a : VA ⟶ A` (first along `h : W ⟶ A`, then along `v : V ⟶ W`), so
it is etale; in particular it is separated, locally quasi-finite and locally of finite
type. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_data_projection_properties"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData_projectionProperties
    (W : StackInGroupoids.{u})
    (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (VA : Scheme.{u})
    (a : yoneda.obj VA ⟶ A.obj)
    (hAet : (MorphismProperty.presheaf (@Etale) a))
    (hAsep : (MorphismProperty.presheaf (@IsSeparated) a))
    (W' : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom W' W)
    (snd : StackInGroupoids.Hom W' (schemeStack VA))
    (hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd h
      (HodgeAtoms.Stack.ofPresheafHom a))
    (P : Scheme.{u}) (pV : P ⟶ V) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hP : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) pW'
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) fst v) :
    IsSeparated pV ∧ LocallyQuasiFinite pV ∧ LocallyOfFiniteType pV := by
  obtain ⟨q, hqpb⟩ := invariantAffineOpenData_projection_presheafPullback
    W V v A h VA a W' snd P pV pW'
    (invariantAffineOpenData_projection_paste
      W V v A h VA a W' fst snd hCart P pV pW' hP)
  haveI : (MorphismProperty.presheaf (@Etale.{u})).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have het : Etale pV :=
    MorphismProperty.of_relative_map
      (MorphismProperty.of_isPullback hqpb hAet)
  haveI : (MorphismProperty.presheaf (@IsSeparated.{u})).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hsep : IsSeparated pV :=
    MorphismProperty.of_relative_map
      (MorphismProperty.of_isPullback hqpb hAsep)
  haveI := het
  exact ⟨hsep, inferInstance, inferInstance⟩

end HodgeAtoms.Stack
