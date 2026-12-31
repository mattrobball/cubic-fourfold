module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The projection of a stack vector bundle, as a morphism over the base. -/
def bundleProj {B : Scheme.{u}} {W : StackOver B}
    (hW : IsDeligneMumford W.X) {d : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW d E) :
    StackOver.Hom (bundleTotalSpace hW bundle) W :=
  CategoryTheory.Over.homMk bundle.proj rfl






end HodgeAtoms.Stack
