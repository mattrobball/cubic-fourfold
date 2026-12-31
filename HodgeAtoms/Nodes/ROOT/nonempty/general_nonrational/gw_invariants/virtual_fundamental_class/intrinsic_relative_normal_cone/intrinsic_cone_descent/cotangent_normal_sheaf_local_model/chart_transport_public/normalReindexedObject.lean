module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Quiv
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack








/-- View an object of a reindexed total category over its original site,
keeping its fibre object. -/
def normalReindexedObject {B D : Type*} [Category* B] [Category* D]
    (r : D ⥤ B) (P : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat)
    (x : (r.op.toPseudofunctor.comp P).CoGrothendieck) : P.CoGrothendieck :=
  (Pseudofunctor.CoGrothendieck.ι P (r.obj x.base)).obj x.fiber







end HodgeAtoms.Stack
