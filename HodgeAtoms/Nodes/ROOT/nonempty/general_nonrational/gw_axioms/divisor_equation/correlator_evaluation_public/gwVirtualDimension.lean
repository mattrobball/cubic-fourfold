module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.NatInt
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack

/-- The virtual dimension `dim Y + c₁(T_Y) · β + n - 3` used by the primary correlator. -/
def gwVirtualDimension (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) : ℤ :=
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  (hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + (n : ℤ) - 3










end HodgeAtoms.Stack
