module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import StacksFrontier.AlgebraicGeometry.Chow.SmoothIntersectionProduct
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.DimensionDropApplications
import Mathlib.LinearAlgebra.TensorProduct.Lift

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
open HodgeAtoms.Chow.StacksHomotopyBridge (tauCeti_chowEquiv)
open scoped Classical

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Join two evaluation cycles at the last and first coordinates, then
discard the common coordinate and restore the order of the markings. -/
@[blueprint "HodgeAtoms.trrCutProduct"]
def trrCutProduct (Y : SmoothProjectiveComplexVariety) {s : ℕ} (I : Finset (Fin s)) (i j : ℤ) :
    letI : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
    TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (I.card + 2)).left i) →ₗ[ℚ]
    TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (Iᶜ.card + 3)).left j) →ₗ[ℚ]
    TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (s + 3)).left
      (i + j - (TopologicalSpace.dim Y.over.left : ℤ))) := by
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
  have ha : IsProper (a.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  have hb : IsProper (b.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  have : IsProper a.left := IsProper.of_comp a.left Y.over.hom
  have : IsProper b.left := IsProper.of_comp b.left Y.over.hom
  have hW : IsProper W.hom := by
    change IsProper (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
    infer_instance
  have : IsProper (q.left ≫ Z.hom) := by rw [Over.w]; exact hW
  have : IsProper q.left := IsProper.of_comp q.left Z.hom
  let C := Stacks.Chow.fieldChowSituation ℂ
  let n := TopologicalSpace.dim Y.over.left
  let d := i + j - (n : ℤ)
  have hd := Stacks.AlgebraicGeometry.relativeDimension_of_smoothOfRelativeDimension Y.over.hom n
  let B := Stacks.Chow.smoothIntersectionProductBilin C
    (fun x _ => Stacks.Chow.fieldChowSituation_dimensionFunction ℂ x)
    Y.over.hom hd a.left b.left i j
  let push := Stacks.Chow.properChowPushforward C W.hom Z.hom q.left (Over.w q) d
    (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence C W.hom Z.hom q.left (Over.w q) d)
  let e₁ := (tauCeti_chowEquiv (a.left ≫ Y.over.hom) i).toIntLinearEquiv.toLinearMap
  let e₂ := (tauCeti_chowEquiv (b.left ≫ Y.over.hom) j).toIntLinearEquiv.toLinearMap
  let e₃ := (tauCeti_chowEquiv Z.hom d).symm.toIntLinearEquiv.toLinearMap
  let K := (((B.comp e₁).compl₂ e₂).compr₂ (e₃.comp push.toIntLinearMap))
  exact LinearMap.liftBaseChange ℚ ((LinearMap.baseChangeHom ℤ ℚ _ _).comp K)

end HodgeAtoms
