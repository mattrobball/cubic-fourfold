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
/-- For a proper map of complex schemes carrying a function to its pullback,
the induced proper map on zero schemes carries the rational Gysin image to
the Gysin image of the proper pushforward. -/
theorem bivariantParameterPush {X Y : Over S₀}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (τ : Y.left ⟶ 𝔸(PUnit.{1}; S₀)) (k : ℤ) :
    let t := τ.appTop (AffineSpace.coord S₀ PUnit.unit)
    let u := (f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit)
    let I := Stacks.Divisors.zeroScheme X.left L₀(X.left) u
    let J := Stacks.Divisors.zeroScheme Y.left L₀(Y.left) t
    ∃ (v : Over.mk (I.subschemeι ≫ X.hom) ⟶ Over.mk (J.subschemeι ≫ Y.hom)) (_ : IsProper v.left),
      v.left ≫ J.subschemeι = I.subschemeι ≫ f.left ∧
      ∀ z : (fun d : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ X.hom d) (k + 1),
      (Stacks.Chow.gysinChowOfInvertible C₀ Y.hom k L₀(Y.left) t).toIntLinearMap.baseChange ℚ
        ((fun d : ℤ => (Stacks.Chow.properChowPushforward C₀ X.hom Y.hom f.left (Over.w f) d
          (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ) (k+1) z) =
      (Stacks.Chow.properChowPushforward C₀ (I.subschemeι ≫ X.hom) (J.subschemeι ≫ Y.hom)
        v.left (Over.w v) k (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ
        ((Stacks.Chow.gysinChowOfInvertible C₀ X.hom k L₀(X.left) u).toIntLinearMap.baseChange ℚ z) := by
  haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  obtain ⟨v, hv, hcomm, hmap⟩ := exists_zeroScheme_map_gysin f τ k
  refine ⟨v, hv, hcomm, ?_⟩
  haveI : IsProper v.left := hv
  haveI : LocallyOfFiniteType (Over.mk (((Stacks.Divisors.zeroScheme X.left L₀(X.left)
      ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ X.hom))).hom :=
    inferInstanceAs (LocallyOfFiniteType (((Stacks.Divisors.zeroScheme X.left L₀(X.left)
      ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ X.hom)))
  haveI : LocallyOfFiniteType (Over.mk (((Stacks.Divisors.zeroScheme Y.left L₀(Y.left)
      (τ.appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ Y.hom))).hom :=
    inferInstanceAs (LocallyOfFiniteType (((Stacks.Divisors.zeroScheme Y.left L₀(Y.left)
      (τ.appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ Y.hom)))
  haveI : IsLocallyNoetherian (Over.mk (((Stacks.Divisors.zeroScheme X.left L₀(X.left)
      ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ X.hom))).left :=
    LocallyOfFiniteType.isLocallyNoetherian (((Stacks.Divisors.zeroScheme X.left L₀(X.left)
      ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ X.hom))
  haveI : IsLocallyNoetherian (Over.mk (((Stacks.Divisors.zeroScheme Y.left L₀(Y.left)
      (τ.appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ Y.hom))).left :=
    LocallyOfFiniteType.isLocallyNoetherian (((Stacks.Divisors.zeroScheme Y.left L₀(Y.left)
      (τ.appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ Y.hom))
  letI : X.left.Over S₀ := ⟨X.hom⟩
  letI : Y.left.Over S₀ := ⟨Y.hom⟩
  letI : (Over.mk (((Stacks.Divisors.zeroScheme X.left L₀(X.left)
      ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ X.hom))).left.Over S₀ :=
    ⟨(Over.mk (((Stacks.Divisors.zeroScheme X.left L₀(X.left)
      ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ X.hom))).hom⟩
  letI : (Over.mk (((Stacks.Divisors.zeroScheme Y.left L₀(Y.left)
      (τ.appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ Y.hom))).left.Over S₀ :=
    ⟨(Over.mk (((Stacks.Divisors.zeroScheme Y.left L₀(Y.left)
      (τ.appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ Y.hom))).hom⟩
  letI : f.left.IsOver S₀ := ⟨Over.w f⟩
  letI : v.left.IsOver S₀ := ⟨Over.w v⟩
  haveI : LocallyOfFiniteType (X.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType X.hom)
  haveI : LocallyOfFiniteType (Y.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType Y.hom)
  haveI : LocallyOfFiniteType ((Over.mk (((Stacks.Divisors.zeroScheme X.left L₀(X.left)
      ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ X.hom))).left ↘ S₀) :=
    inferInstanceAs (LocallyOfFiniteType (Over.mk (((Stacks.Divisors.zeroScheme X.left L₀(X.left)
      ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ X.hom))).hom)
  haveI : LocallyOfFiniteType ((Over.mk (((Stacks.Divisors.zeroScheme Y.left L₀(Y.left)
      (τ.appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ Y.hom))).left ↘ S₀) :=
    inferInstanceAs (LocallyOfFiniteType (Over.mk (((Stacks.Divisors.zeroScheme Y.left L₀(Y.left)
      (τ.appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ Y.hom))).hom)
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul q b' =>
    set b := (tauCeti_chowEquiv X.hom (k + 1)).symm b' with hbdef
    set c := (tauCeti_chowEquiv (Over.mk (((Stacks.Divisors.zeroScheme X.left L₀(X.left)
        ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ X.hom))).hom k).symm
      (Stacks.Chow.gysinChowOfInvertible C₀ X.hom k L₀(X.left)
        ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit)) b') with hcdef
    have hb : tauCeti_chowEquiv X.hom (k + 1) b = b' := by
      rw [hbdef]; exact AddEquiv.apply_symm_apply _ _
    have hc : tauCeti_chowEquiv (Over.mk (((Stacks.Divisors.zeroScheme X.left L₀(X.left)
        ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ X.hom))).hom k c =
        Stacks.Chow.gysinChowOfInvertible C₀ X.hom k L₀(X.left)
          ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))
          (tauCeti_chowEquiv X.hom (k + 1) b) := by
      rw [hcdef, AddEquiv.apply_symm_apply, hb]
    have h1 := hmap b c hc
    have hf := tauCeti_chowEquiv_map_proper f (k + 1) b
    have hv2 := tauCeti_chowEquiv_map_proper v k c
    have step1 : (Stacks.Chow.properChowPushforward C₀ X.hom Y.hom f.left (Over.w f) (k + 1)
        (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)) b' =
        tauCeti_chowEquiv Y.hom (k + 1) (Chow.ChowGroup.map ℂ f.left b) := by
      rw [← hb]; exact hf.symm
    have hc2 : tauCeti_chowEquiv (Over.mk (((Stacks.Divisors.zeroScheme X.left L₀(X.left)
        ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ X.hom))).hom k c =
        Stacks.Chow.gysinChowOfInvertible C₀ X.hom k L₀(X.left)
          ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit)) b' := by
      rw [hb] at hc; exact hc
    have step2 : (Stacks.Chow.gysinChowOfInvertible C₀ Y.hom k L₀(Y.left)
        (τ.appTop (AffineSpace.coord S₀ PUnit.unit)))
        ((Stacks.Chow.properChowPushforward C₀ X.hom Y.hom f.left (Over.w f) (k + 1)
          (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)) b') =
        tauCeti_chowEquiv (Over.mk (((Stacks.Divisors.zeroScheme Y.left L₀(Y.left)
          (τ.appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ Y.hom))).hom k
          (Chow.ChowGroup.map ℂ v.left c) :=
      (congrArg _ step1).trans h1.symm
    have step3 : (Stacks.Chow.properChowPushforward C₀
        (((Stacks.Divisors.zeroScheme X.left L₀(X.left)
          ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ X.hom))
        (((Stacks.Divisors.zeroScheme Y.left L₀(Y.left)
          (τ.appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ Y.hom))
        v.left (Over.w v) k (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _))
        ((Stacks.Chow.gysinChowOfInvertible C₀ X.hom k L₀(X.left)
          ((f.left ≫ τ).appTop (AffineSpace.coord S₀ PUnit.unit))) b') =
        tauCeti_chowEquiv (Over.mk (((Stacks.Divisors.zeroScheme Y.left L₀(Y.left)
          (τ.appTop (AffineSpace.coord S₀ PUnit.unit))).subschemeι ≫ Y.hom))).hom k
          (Chow.ChowGroup.map ℂ v.left c) :=
      (congrArg _ hc2.symm).trans hv2.symm
    simp only [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap]
    exact congrArg (TensorProduct.tmul ℤ q) (step2.trans step3.symm)
  | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
end HodgeAtoms.Stack
