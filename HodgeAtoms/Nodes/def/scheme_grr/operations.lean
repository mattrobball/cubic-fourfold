module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionStructureSheaf
public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.GysinChernCharacter
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.ChernPolynomial
public import StacksFrontier.AlgebraicGeometry.Chow.ExteriorProductBivariant
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTensorChernClasses

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- A rational polynomial in the Chern classes `c_1, ..., c_r` of a bundle; the variable
`i : Fin r` stands for `c_{i+1}`. -/
@[blueprint "scheme_grr.chern_eval"]
def chernEval (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
    (E : X.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    {r : ℕ} (P : MvPolynomial (Fin r) ℚ) : rationalTotalChowClass C sX :=
  ∑ m ∈ P.support, (P.coeff m) ⊗ₜ[ℤ] chernPolynomialClass C sX E
    (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1)

/-- The degree `p` part of a total class, acting on rational Chow groups. -/
@[blueprint "scheme_grr.total_cap"]
def totalCap (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
    (p : ℕ) (c : rationalTotalChowClass C sX) :
    Module.End ℚ (DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sX j) :=
  rationalChowCap C (gysinSystemOfInvertible C) sX p
    (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
      (TotalChowClass.componentAddHom C sX p).toIntLinearMap c)

/-- The Gysin map of a regular closed immersion on rational Chow groups. -/
@[blueprint "scheme_grr.regular_gysin"]
def regularGysin (C : ChowSituation.{u}) {Z X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) :
    (DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sX j) →ₗ[ℚ]
      DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (i ≫ sX) j :=
  rationalChowMap C (i ≫ sX) sX (fun n => n - (r : ℤ)) fun n =>
    (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).capTargetHom C _ _ _ _ _ _ n

/-- The Gysin map of a regular closed immersion `i : Z ⟶ X` along a test map `g : V ⟶ X`,
from the rational Chow groups of `V` to those of `Z ×_X V`. -/
@[blueprint "scheme_grr.regular_gysin_along"]
def regularGysinAlong (C : ChowSituation.{u}) {Z X V : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (g : V ⟶ X) [LocallyOfFiniteType g] :
    (DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (g ≫ sX) j) →ₗ[ℚ]
      DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (pullback.fst i g ≫ i ≫ sX) j :=
  rationalChowMap C (pullback.fst i g ≫ i ≫ sX) (g ≫ sX) (fun n => n - (r : ℤ)) fun n =>
    (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g n

/-- Flat pullback of relative dimension `d` on rational Chow groups. -/
@[blueprint "scheme_grr.flat_pullback"]
def flatPull (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sY : Y ⟶ C.S)
    [LocallyOfFiniteType sY] (f : X ⟶ Y) [LocallyOfFiniteType f] [Flat f] (d : ℕ)
    (hd : Stacks.AlgebraicGeometry.RelativeDimension f d) :
    (DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sY j) →ₗ[ℚ]
      DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (f ≫ sY) j :=
  rationalChowMap C (f ≫ sY) sY (fun n => n + (d : ℤ)) fun n =>
    flatPullbackChowOfRelativeDimension C (f ≫ sY) sY f rfl d hd n

end HodgeAtoms.SchemeGRR
