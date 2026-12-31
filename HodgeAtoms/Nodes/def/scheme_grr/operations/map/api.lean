module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import all HodgeAtoms.Nodes.«def».scheme_grr.operations

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- Flat pullback on rational Chow groups is induced by flat pullback in each degree. -/
theorem flatPull_eq_map (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sY : Y ⟶ C.S)
    [LocallyOfFiniteType sY] (f : X ⟶ Y) [LocallyOfFiniteType f] [Flat f] (d : ℕ)
    (hd : Stacks.AlgebraicGeometry.RelativeDimension f d) :
    flatPull C sY f d hd = rationalChowMap C (f ≫ sY) sY (fun n => n + (d : ℤ)) fun n =>
      flatPullbackChowOfRelativeDimension C (f ≫ sY) sY f rfl d hd n := by
  rw [flatPull]

/-- The Gysin map along a test map is induced by the bivariant class in each degree. -/
theorem regularGysinAlong_eq_map (C : ChowSituation.{u}) {Z X V : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (g : V ⟶ X) [LocallyOfFiniteType g] :
    regularGysinAlong C sX i hreg g =
      rationalChowMap C (pullback.fst i g ≫ i ≫ sX) (g ≫ sX) (fun n => n - (r : ℤ)) fun n =>
        (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g n := by
  rw [regularGysinAlong]

end HodgeAtoms.SchemeGRR
