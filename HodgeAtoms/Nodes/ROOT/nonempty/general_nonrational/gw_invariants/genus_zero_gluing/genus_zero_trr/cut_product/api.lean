module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_product
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_product
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import StacksFrontier.AlgebraicGeometry.Chow.SmoothIntersectionProduct
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.DimensionDropApplications
import Mathlib.LinearAlgebra.TensorProduct.Lift

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
open HodgeAtoms.Chow.StacksHomotopyBridge (tauCeti_chowEquiv)
open scoped Classical

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

/-- On pure tensors the cut operation multiplies coefficients and pushes
forward the integral smooth intersection product over the common label. -/
theorem trrCutProduct_tmul (Y : SmoothProjectiveComplexVariety) {s : ℕ} (I : Finset (Fin s))
    (i j : ℤ) (u v : ℚ) :
    letI : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
    letI : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
    letI : ∀ n, LocallyOfFiniteType (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
    let π (n : ℕ) (r : Fin n) : schemePower Y.over n ⟶ Y.over :=
      Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
        (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
    let L := schemePower Y.over (I.card + 2)
    let R := schemePower Y.over (Iᶜ.card + 3)
    let Z := schemePower Y.over (s + 3)
    let a := π _ (Fin.last (I.card + 1))
    let b := π (Iᶜ.card + 3) 0
    let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
    let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
      (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
    let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
      (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
    let tail (t : Fin s) : W ⟶ Y.over :=
      if h : t ∈ I then l ≫ π _ (((I.orderIsoOfFin rfl).symm ⟨t, h⟩).succ.castSucc)
      else r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).succ.succ.succ)
    let q : W ⟶ Z := schemePowerLift Y.over _ (Fin.cons (l ≫ π _ 0)
      (Fin.cons (r ≫ π _ 1) (Fin.cons (r ≫ π _ 2) tail)))
    letI ha : IsProper (a.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
    letI hb : IsProper (b.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
    letI : IsProper a.left := IsProper.of_comp a.left Y.over.hom
    letI : IsProper b.left := IsProper.of_comp b.left Y.over.hom
    letI hW : IsProper W.hom := by
      change IsProper (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
      infer_instance
    letI : IsProper (q.left ≫ Z.hom) := by rw [Over.w]; exact hW
    letI : IsProper q.left := IsProper.of_comp q.left Z.hom
    let C := Stacks.Chow.fieldChowSituation ℂ
    let n := TopologicalSpace.dim Y.over.left
    let d := i + j - (n : ℤ)
    letI hd := Stacks.AlgebraicGeometry.relativeDimension_of_smoothOfRelativeDimension Y.over.hom n
    let B := Stacks.Chow.smoothIntersectionProductBilin C
      (fun x _ => Stacks.Chow.fieldChowSituation_dimensionFunction ℂ x)
      Y.over.hom hd a.left b.left i j
    let push := Stacks.Chow.properChowPushforward C W.hom Z.hom q.left (Over.w q) d
      (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence C W.hom Z.hom q.left (Over.w q) d)
    let e₁ := (tauCeti_chowEquiv (a.left ≫ Y.over.hom) i).toIntLinearEquiv.toLinearMap
    let e₂ := (tauCeti_chowEquiv (b.left ≫ Y.over.hom) j).toIntLinearEquiv.toLinearMap
    let e₃ := (tauCeti_chowEquiv Z.hom d).symm.toIntLinearEquiv.toLinearMap
    ∀ (x : ChowGroup L.left i) (y : ChowGroup R.left j),
      trrCutProduct Y I i j (u ⊗ₜ[ℤ] x) (v ⊗ₜ[ℤ] y) =
        (u * v) ⊗ₜ[ℤ] e₃ (push (B (e₁ x) (e₂ y))) := by
  dsimp only [trrCutProduct]
  intro x y
  rw [LinearMap.liftBaseChange_tmul, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.baseChangeHom_apply, LinearMap.baseChange_tmul]
  rfl

end HodgeAtoms
