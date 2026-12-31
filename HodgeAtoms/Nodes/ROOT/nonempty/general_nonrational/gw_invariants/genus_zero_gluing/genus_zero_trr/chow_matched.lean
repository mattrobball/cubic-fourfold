module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_product.api
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import StacksFrontier.AlgebraicGeometry.Chow.SmoothIntersectionProduct
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.DimensionDropApplications
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.power_head
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_intersection
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinTransversal

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
open HodgeAtoms.Chow.StacksHomotopyBridge (tauCeti_chowEquiv)
open scoped Classical

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

open Stacks.WeilCohomology

/-- Matching cycles over the shared label gives the intersection of their
pullbacks on the matched power, in codimension grading. -/
@[blueprint "HodgeAtoms.trrChow_matched"]
theorem trrChow_matched (Y : SmoothProjectiveComplexVariety) {s : ℕ} (I : Finset (Fin s))
    (i j : ℤ) :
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
    let a := π _ (Fin.last (I.card + 1))
    let b := π (Iᶜ.card + 3) 0
    let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
    let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
      (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
    let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
      (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
    letI ha : IsProper (a.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
    letI hb : IsProper (b.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
    letI : IsProper a.left := IsProper.of_comp a.left Y.over.hom
    letI : IsProper b.left := IsProper.of_comp b.left Y.over.hom
    letI hW : IsProper W.hom := by
      change IsProper (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
      infer_instance
    letI : IsProper l.left := by
      change IsProper (pullback.fst a.left b.left)
      infer_instance
    letI : IsProper r.left := by
      change IsProper (pullback.snd a.left b.left)
      infer_instance
    let C := Stacks.Chow.fieldChowSituation ℂ
    let n := TopologicalSpace.dim Y.over.left
    let d := i + j - (n : ℤ)
    letI hd := Stacks.AlgebraicGeometry.relativeDimension_of_smoothOfRelativeDimension Y.over.hom n
    let B := Stacks.Chow.smoothIntersectionProductBilin C
      (fun x _ => Stacks.Chow.fieldChowSituation_dimensionFunction ℂ x)
      Y.over.hom hd a.left b.left i j
    let D := (I.card + 2) * n
    let E := (Iᶜ.card + 2) * n
    let c := (D : ℤ) - i
    let e := ((n + E : ℕ) : ℤ) - j
    ∀ [Smooth L.hom] [Smooth R.hom] [Smooth W.hom]
      (x : ChowGroup L.left i) (y : ChowGroup R.left j),
    chowGroupToCodimension W.hom d (c + e)
        (B (tauCeti_chowEquiv (a.left ≫ Y.over.hom) i x)
          (tauCeti_chowEquiv (b.left ≫ Y.over.hom) j y)) =
      Stacks.Chow.codimensionIntersectionProduct ℂ W.hom c e
        (Stacks.Chow.codimensionGysin W.hom L.hom (Over.w l) c
          (chowGroupToCodimension L.hom i c (tauCeti_chowEquiv L.hom i x)))
        (Stacks.Chow.codimensionGysin W.hom R.hom (Over.w r) e
          (chowGroupToCodimension R.hom j e (tauCeti_chowEquiv R.hom j y))) := by
  intro π L R a b W l r C n d B D E c e hL hR hW x y
  let N := n
  let : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).1
  let : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
  let : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
  let : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
  let U := schemePower Y.over (Iᶜ.card + 2)
  let t : R ⟶ U := schemePowerDropFirst Y.over (Iᶜ.card + 2)
  have hr : IsPullback b.left t.left Y.over.hom U.hom :=
    trrPower_head_pullback Y.over (Iᶜ.card + 2)
  have hp : IsPullback l.left r.left a.left b.left := IsPullback.of_hasPullback _ _
  have hw := hp.paste_vert hr
  rw [Over.w a] at hw
  let : SmoothOfRelativeDimension D L.hom := schemePower_smoothOfRelativeDimension Y.over N _
  let : SmoothOfRelativeDimension E U.hom := schemePower_smoothOfRelativeDimension Y.over N _
  let : SmoothOfRelativeDimension (N + E) R.hom := by
    rw [show N + E = (Iᶜ.card + 3) * N by unfold E N; ring]
    exact schemePower_smoothOfRelativeDimension Y.over N _
  obtain ⟨hWi, hWs, hWp⟩ := trrCutProduct_space D E l (r ≫ t) hw
  let : IsProper (a.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  let : IsProper (b.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  let : IsProper a.left := IsProper.of_comp a.left Y.over.hom
  let : IsProper b.left := IsProper.of_comp b.left Y.over.hom
  let : Smooth (a.left ≫ Y.over.hom) := by rw [Over.w]; exact hL
  let : Smooth (b.left ≫ Y.over.hom) := by rw [Over.w]; exact hR
  let : Smooth (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom)) := hW
  let : IsProper l.left := inferInstanceAs (IsProper (pullback.fst a.left b.left))
  let : IsProper r.left := inferInstanceAs (IsProper (pullback.snd a.left b.left))
  have da := relativeDimension_congr (Over.w a).symm
    (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension D L.hom)
  have db := relativeDimension_congr (Over.w b).symm
    (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension (N + E) R.hom)
  have dm := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension (D + E) W.hom
  have hz := trrChow_intersection Y.over.hom
    (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension N Y.over.hom)
    a.left b.left da db dm (by omega) i j c e (by unfold c; omega) (by unfold e; omega)
    (tauCeti_chowEquiv (a.left ≫ Y.over.hom) i x) (tauCeti_chowEquiv (b.left ≫ Y.over.hom) j y)
  have changeBase {S : Scheme} [IsLocallyNoetherian S]
      {p q : S ⟶ (Stacks.Chow.fieldChowSituation ℂ).S} [Smooth p] [Smooth q] (h : p = q)
      (k m : ℤ) (v : ChowGroup S k) :
      HEq (chowGroupToCodimension p k m (tauCeti_chowEquiv p k v))
        (chowGroupToCodimension q k m (tauCeti_chowEquiv q k v)) := by
    subst q
    rfl
  refine hz.trans ?_
  exact congrArg₂ (fun v w => Stacks.Chow.codimensionIntersectionProduct ℂ W.hom c e v w)
    (trrChow_gysin_congr (Over.w a) rfl _ (Over.w l) (changeBase (Over.w a) i c x))
    (trrChow_gysin_congr (Over.w b) rfl _ (Over.w r) (changeBase (Over.w b) j e y))

end HodgeAtoms
