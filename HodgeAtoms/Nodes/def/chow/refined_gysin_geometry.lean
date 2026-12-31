module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The total space of a stack vector bundle, equipped with the structure map to the base. -/
def bundleTotalSpace {B : Scheme.{u}} {W : StackOver B}
    (hW : IsDeligneMumford W.X) {d : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW d E) : StackOver B :=
  ⟨bundle.total, bundle.proj.vcomp W.toBase⟩







end HodgeAtoms.Stack
