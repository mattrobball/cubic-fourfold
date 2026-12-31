module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_chart
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_unit_push
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_scheme_push
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import StacksFrontier.AlgebraicGeometry.Chow.ExteriorProductDedekind.GysinTrivial
import StacksFrontier.AlgebraicGeometry.Chow.GysinFundamentalClass
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Chow.StacksHomotopyBridge
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "L₀(" X ")" => Stacks.AlgebraicGeometry.Scheme.unitModule X

/-- The rational Gysin map for a function kills every class pushed forward from
the zero scheme, even when the function is a zero divisor. -/
theorem bivariantParameterSupported (Y : Over S₀) [LocallyOfFiniteType Y.hom]
    (t : Γ(Y.left, ⊤)) (k : ℤ) :
    let J := Stacks.Divisors.zeroScheme Y.left L₀(Y.left) t
    ∀ z : (fun d : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ (J.subschemeι ≫ Y.hom) d) (k+1),
      (Stacks.Chow.gysinChowOfInvertible C₀ Y.hom k L₀(Y.left) t).toIntLinearMap.baseChange ℚ
        ((fun d : ℤ => (Stacks.Chow.properChowPushforward C₀ (J.subschemeι ≫ Y.hom) Y.hom
          J.subschemeι rfl d (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ)
          (k+1) z) = 0 := by
  intro J z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | tmul q a =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    exact (congrArg (fun x => q ⊗ₜ[ℤ] x)
      (Stacks.Chow.gysinChowOfInvertible_pushforward_eq_zero C₀ Y.hom k L₀(Y.left) t
        (Iso.refl _) a)).trans (TensorProduct.tmul_zero _ q)

end HodgeAtoms.Stack
