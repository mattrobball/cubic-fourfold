module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space_public.integral_coarse_moduli_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- An open immersion from an integral scheme into the selected coarse space
of an integral closed substack has dense range on points: its range is a
nonempty open subset of the irreducible point space of the coarse space. -/
@[blueprint "coarse_open_immersion_points_dense_range"]
theorem coarseOpenImmersion_points_denseRange {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (A : Scheme.{u}) (hA : IsIntegral A)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA) :
    DenseRange (Points.map jA) := by
  classical
  let c := selectedCoarseDenseAffineOpen S W
  have hInt : integralAlgebraicSpace c.1.left :=
    integral_coarse_moduli_space S W c.1.left
      ⟨c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.1.left,
        c.2.2.2.2.2.2.2.1⟩
  letI : IrreducibleSpace (Points c.1.left.obj) := hInt.2.2
  have hopen : IsOpen (Set.range (Points.map jA)) :=
    presheafOpen_range_isOpen jA hjA
  have hne : (Set.range (Points.map jA)).Nonempty := by
    letI := hA
    exact ⟨Points.map jA (schemePoint A (genericPoint A)),
      ⟨schemePoint A (genericPoint A), rfl⟩⟩
  exact hopen.dense hne

end HodgeAtoms.Stack
