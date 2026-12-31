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

variable (C : ChowSituation.{u})

theorem chernEval_eq {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
    (E : X.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    {r : ℕ} (P : MvPolynomial (Fin r) ℚ) :
    chernEval C sX E P = ∑ m ∈ P.support, (P.coeff m) ⊗ₜ[ℤ] chernPolynomialClass C sX E
      (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1) := by
  rw [chernEval]

theorem totalCap_eq {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (p : ℕ)
    (c : rationalTotalChowClass C sX) :
    totalCap C sX p c = rationalChowCap C (gysinSystemOfInvertible C) sX p
      (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
        (TotalChowClass.componentAddHom C sX p).toIntLinearMap c) := by
  rw [totalCap]

theorem totalCap_tmul {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (p : ℕ)
    (a : ℚ) (c : TotalChowClass C sX) :
    totalCap C sX p (a ⊗ₜ[ℤ] c) = rationalChowCap C (gysinSystemOfInvertible C) sX p
      (a ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX p c) := by
  rw [totalCap_eq, TensorProduct.map_tmul, LinearMap.id_apply, AddMonoidHom.coe_toIntLinearMap]

theorem totalCap_add {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (p : ℕ)
    (c c' : rationalTotalChowClass C sX) :
    totalCap C sX p (c + c') = totalCap C sX p c + totalCap C sX p c' := by
  rw [totalCap_eq, totalCap_eq, totalCap_eq, map_add, map_add]

theorem regularGysin_of_tmul {Z X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (n : ℤ) (a : ℚ) (α : chowGroup C sX n) :
    regularGysin C sX i hreg (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sX j) n (a ⊗ₜ α)) =
      DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (i ≫ sX) j) (n - r)
        (a ⊗ₜ (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).capTargetHom C _ _ _ _ _ _ n
          α) :=
  rationalChowMap_of_tmul C _ _ _ _ n a α

theorem regularGysinAlong_of_tmul {Z X V : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (g : V ⟶ X) [LocallyOfFiniteType g]
    (n : ℤ) (a : ℚ) (α : chowGroup C (g ≫ sX) n) :
    regularGysinAlong C sX i hreg g
        (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (g ≫ sX) j) n (a ⊗ₜ α)) =
      DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (pullback.fst i g ≫ i ≫ sX) j) (n - r)
        (a ⊗ₜ (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g n α) :=
  rationalChowMap_of_tmul C _ _ _ _ n a α

theorem flatPull_of_tmul {X Y : Scheme.{u}} (sY : Y ⟶ C.S)
    [LocallyOfFiniteType sY] (f : X ⟶ Y) [LocallyOfFiniteType f] [Flat f] (d : ℕ)
    (hd : Stacks.AlgebraicGeometry.RelativeDimension f d) (n : ℤ) (a : ℚ)
    (α : chowGroup C sY n) :
    flatPull C sY f d hd (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sY j) n (a ⊗ₜ α)) =
      DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (f ≫ sY) j) (n + d)
        (a ⊗ₜ flatPullbackChowOfRelativeDimension C (f ≫ sY) sY f rfl d hd n α) :=
  rationalChowMap_of_tmul C _ _ _ _ n a α

end HodgeAtoms.SchemeGRR
