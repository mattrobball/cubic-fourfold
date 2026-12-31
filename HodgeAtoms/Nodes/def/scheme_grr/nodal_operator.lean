module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.nodal_resolution
public import HodgeAtoms.Nodes.«def».scheme_grr.node_series
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree)
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- The degree `k` part of the Todd class of a nodal curve `X` along a test map `g : Y ⟶ X`:
`B_k / k!` times the `k`-th power of the dualizing class, plus the contribution of the nodes. -/
@[blueprint "scheme_grr.nodal_operator"]
def nodalOperator {r m : ℕ} (D : NodalResolution X r m) (g : Y ⟶ X) [LocallyOfFiniteType g]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj D.dualizing)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃)] (k : ℕ) :
    Module.End ℚ (DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (g ≫ sX) j) :=
  haveI := D.closed
  (bernoulli k / k.factorial : ℚ) •
      lineCap C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.dualizing) ^ k +
    rationalProperChowPushforward C (pullback.fst D.inc g ≫ D.inc ≫ sX) (g ≫ sX)
        (f := pullback.snd D.inc g)
        (by rw [← Category.assoc, ← pullback.condition, Category.assoc]) ∘ₗ
      nodeCoeff
        (lineCap C (pullback.fst D.inc g ≫ D.inc ≫ sX)
          ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁))
        (lineCap C (pullback.fst D.inc g ≫ D.inc ≫ sX)
          ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃)) k ∘ₗ
      regularGysinAlong C sX D.inc D.regular g

end HodgeAtoms.SchemeGRR
