module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_good_pair
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite
open scoped MonObj

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

variable {S : Scheme.{u}}



/-- The torsor of a field-based Edidin--Graham good pair as an object of the quotient stack. -/
def EdidinGrahamGoodPair.torsorObject {K : Type u} [Field K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G] {c : ℕ}
    (a : EdidinGrahamGoodPair G c) :
    QuotientStackObj G (Over.mk (𝟙 (Spec (CommRingCat.of K)))) a.quotient := by
  letI := a.action
  exact {
    E := a.openTorsor.E
    π := a.openTorsor.π
    act := a.openTorsor.act
    isTorsor := a.openTorsor.isTorsor
    eps := Over.mkIdTerminal.from _
    isEquivariant := ⟨Over.mkIdTerminal.hom_ext _ _⟩ }


end HodgeAtoms.Stack
