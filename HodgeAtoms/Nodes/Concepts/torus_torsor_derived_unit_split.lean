module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.Topology.Algebra.ProperAction.Basic
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.unit_from_cartesian


@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The character-zero coefficient retracts the unit of pullback along a principal split-torus bundle.
BT is the quotient stack [S/T] of the point by the rank-`r` split torus; the point is the R-point
`Spec R → BT`. -/
@[blueprint "torus_torsor_derived_unit_split"]
theorem torusTorsorDerivedUnitSplit {R : Type u} [CommRing R] (r : ℕ)
    {P Z : StackOver (Spec (CommRingCat.of R))} (q : StackOver.Hom P Z)
    (hP : IsDeligneMumford P.X) (hZ : IsDeligneMumford Z.X)
    (K : DerivedCategory (DifferentialStackModules Z.X)) (hK : IsDmSmallQcoh hZ K) :
    let S := Spec (CommRingCat.of R)
    let T := TauCeti.SplitTorus.groupScheme R (ULift (Fin r))
    let point := Over.mk (𝟙 S)
    let B := quotientStackOver T.X point
    ∀ (z : StackOver.Hom Z B) (e : StackOver.Hom (schemeOverStack point) B)
      (p : StackOver.Hom P (schemeOverStack point)),
      IsTwoCartesian q.left p.left z.left e.left →
      Nonempty (SplitMono ((Sheaf.derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism q.left hZ hP)).derivedAdj.unit.app K)) := by
  exact torusTorsor_unit_from_cartesian r q hP hZ K hK

end HodgeAtoms
