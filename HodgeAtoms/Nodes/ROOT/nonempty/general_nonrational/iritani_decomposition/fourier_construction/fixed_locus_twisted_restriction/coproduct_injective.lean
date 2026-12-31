module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_stack_glue_objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coproduct_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coproduct_cell
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] CategoryTheory.uliftCategory


open scoped Bicategory
set_option backward.isDefEq.respectTransparency false

open Bicategory

/-- The Yoneda inclusions of the summands detect equality of
modifications with target any stack in groupoids. -/
theorem bigJFixed_coproduct_injective (X : StackInGroupoids.{u}) {I : Type v} [Small.{u} I]
    (U : I → Scheme.{u}) (x y : (schemeStack (∐ U)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    let m (i : I) : (schemeStack (U i)).toSchPseudofunctor ⟶ (schemeStack (∐ U)).toSchPseudofunctor :=
      Pseudofunctor.ofPresheafMap (yoneda.map (Limits.Sigma.ι U i))
    ∀ f g : x ⟶ y, (∀ i, Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (m i) f =
      Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (m i) g) → f = g := by
  intro m
  have he (i : I) : schemeStackMap (Limits.Sigma.ι U i) = m i := schemeStackMap_def _
  rw [show m = (fun i => schemeStackMap (Limits.Sigma.ι U i)) from funext fun i => (he i).symm]
  intro f g h
  exact (bigJFixed_coproduct_cell X U x y).1 (funext h)

end HodgeAtoms.Stack
