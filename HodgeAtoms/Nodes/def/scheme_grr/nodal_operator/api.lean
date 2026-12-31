module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.nodal_operator
import all HodgeAtoms.Nodes.«def».scheme_grr.nodal_operator

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree)
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

theorem nodalOperator_eq (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] {r m : ℕ} (D : NodalResolution X r m) (g : Y ⟶ X)
    [LocallyOfFiniteType g] [IsClosedImmersion D.inc]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj D.dualizing)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃)] (k : ℕ) :
    nodalOperator C sX D g k =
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
        regularGysinAlong C sX D.inc D.regular g := by
  rw [nodalOperator]

end HodgeAtoms.SchemeGRR
