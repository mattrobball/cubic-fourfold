module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Flat

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Let `y` be a family of marked maps to `Y` and `p : Y ⟶ B` a morphism. If `y` lies over `B` after pullback to
a flat covering family of its base, then `y` lies over `B`. -/
theorem markedMap_over_of_flat_cover {S Y B : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (p : Y ⟶ B) (m : Fin n) {y : P.fullsubcategory.CoGrothendieck} {J : Type}
    (x : J → P.fullsubcategory.CoGrothendieck) (f : ∀ j, x j ⟶ y)
    (hf : ∀ j, Flat (f j).base.left)
    (hs : ∀ t : y.base.left, ∃ (j : J) (s : (x j).base.left), (f j).base.left s = t)
    (hx : ∀ j, (x j).fiber.obj.of.obj.map ≫ pullback.fst sY (x j).base.hom ≫ p =
      (x j).fiber.obj.of.obj.curve.toBase ≫ (x j).fiber.obj.of.obj.curve.marking m ≫
        (x j).fiber.obj.of.obj.map ≫ pullback.fst sY (x j).base.hom ≫ p) :
    y.fiber.obj.of.obj.map ≫ pullback.fst sY y.base.hom ≫ p =
      y.fiber.obj.of.obj.curve.toBase ≫ y.fiber.obj.of.obj.curve.marking m ≫
        y.fiber.obj.of.obj.map ≫ pullback.fst sY y.base.hom ≫ p := by
  let u (j : J) := markedMapTotalCurveMap P (f j)
  have sq (j : J) : IsPullback (u j) (x j).fiber.obj.of.obj.curve.toBase
      y.fiber.obj.of.obj.curve.toBase (f j).base.left :=
    ((exists_markedMapTotalCurveMap_iff P (f j).base (u j)).mp ⟨f j, rfl, rfl⟩).1
  have hu (j : J) : Flat (u j) :=
    MorphismProperty.of_isPullback (P := @Flat) (sq j).flip (hf j)
  have hflat : Flat (Sigma.desc u) := IsZariskiLocalAtSource.sigmaDesc (P := @Flat) hu
  have hsurj : Surjective (Sigma.desc u) := by
    refine ⟨fun c => ?_⟩
    obtain ⟨j, s, hj⟩ := hs (y.fiber.obj.of.obj.curve.toBase c)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback c s hj.symm
    refine ⟨Sigma.ι (fun j => (x j).fiber.obj.of.obj.curve.total) j ((sq j).isoPullback.inv z), ?_⟩
    have h : (sq j).isoPullback.inv ≫ Sigma.ι (fun j => (x j).fiber.obj.of.obj.curve.total) j ≫
        Sigma.desc u = pullback.fst _ _ :=
      (congrArg ((sq j).isoPullback.inv ≫ ·) (Sigma.ι_comp_desc u j)).trans
        (sq j).isoPullback_inv_fst
    have h' : ((sq j).isoPullback.inv ≫ Sigma.ι (fun j => (x j).fiber.obj.of.obj.curve.total) j ≫
        Sigma.desc u) z = c := by
      rw [h]
      exact hz
    exact h'
  have : Epi (Sigma.desc u) := Flat.epi_of_flat_of_surjective _
  rw [← cancel_epi (Sigma.desc u)]
  refine Sigma.hom_ext _ _ fun j => ?_
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
  obtain ⟨h1, h2, h3⟩ := markedMapTotalCurveMap_comm P (f j)
  have h3' := congrArg (· ≫ p) h3
  have h1' := congrArg (· ≫ y.fiber.obj.of.obj.curve.marking m ≫
    y.fiber.obj.of.obj.map ≫ pullback.fst sY y.base.hom ≫ p) h1
  have h2' := congrArg (fun q => (x j).fiber.obj.of.obj.curve.toBase ≫ q ≫
    y.fiber.obj.of.obj.map ≫ pullback.fst sY y.base.hom ≫ p) (h2 m)
  have h4 := congrArg (fun q => (x j).fiber.obj.of.obj.curve.toBase ≫
    (x j).fiber.obj.of.obj.curve.marking m ≫ q) h3'
  simp only [Category.assoc] at h1' h2' h3' h4
  exact h3'.trans ((hx j).trans (h4.symm.trans (h2'.trans h1'.symm)))

end HodgeAtoms
