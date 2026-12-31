module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties_public.integralClosedSubstack_whole_properties

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u



/-- View an integral closed substack `W` of `Y` as the whole integral closed substack of
`W.W.toStackOver Y`. -/
def wholeIntegralClosedSubstack {B : Scheme.{u}} (Y : StackOver B)
    (W : IntegralClosedSubstack Y) :
    IntegralClosedSubstack (W.W.toStackOver Y) :=
  let Wtop : ClosedSubstack (W.W.toStackOver Y).X :=
    ClosedSubstack.top W.W.toStack
  have hWprops := private_decl% (integralClosedSubstack_whole_properties Y W)
  { isSeparated := hWprops.1
    isFiniteType := hWprops.2.1
    isDeligneMumford := hWprops.2.2.1
    W := Wtop
    irreducible := hWprops.2.2.2.1
    etaleAtlas_exists := hWprops.2.2.2.2.1
    etaleAtlases_reduced := hWprops.2.2.2.2.2.1
    dimension := W.dimension
    dimension_eq_atlas := hWprops.2.2.2.2.2.2 }






end HodgeAtoms.Stack
