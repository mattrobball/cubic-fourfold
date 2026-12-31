module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u u₁ v₁

/-- Pasting the two given 2-Cartesian squares along their common edge
`fst : W' ⟶ W` gives the outer 2-Cartesian square over `a` and the composite
`v` followed by `h`, with top edge `pW'` followed by `snd` and left edge `pV`. -/
@[blueprint "invariant_affine_open_data_projection_paste"]
theorem invariantAffineOpenData_projection_paste
    (W : StackInGroupoids.{u})
    (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (VA : Scheme.{u})
    (a : yoneda.obj VA ⟶ A.obj)
    (W' : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom W' W)
    (snd : StackInGroupoids.Hom W' (schemeStack VA))
    (hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd h
      (HodgeAtoms.Stack.ofPresheafHom a))
    (P : Scheme.{u}) (pV : P ⟶ V) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hP : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) pW'
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) fst v) :
    HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) (D := ofAlgSpace A) (pW'.vcomp snd)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV))
      (HodgeAtoms.Stack.ofPresheafHom a) (v.vcomp h) := by
  -- Transpose `hCart` so that `fst` becomes its left edge; then `hP` is the
  -- apex square over that left edge, and the vertical pasting lemma applies.
  exact isTwoCartesian_paste_left (isTwoCartesian_swap hCart) hP rfl rfl

end HodgeAtoms.Stack
