module

public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Topology.JacobsonSpace

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

noncomputable section

/-- Every complex point of the target of a surjective locally finite type morphism of schemes
over `Spec ℂ` lifts to a complex point of the source. -/
theorem exists_complexPoint_lift_of_surjective {X Y : Over Sℂ} (f : X ⟶ Y)
    [Surjective f.left] [LocallyOfFiniteType f.left]
    (p : ComplexPoint Y) : ∃ q : ComplexPoint X, Point.map f q = p := by
  let P := pullback f.left p.left
  let snd := pullback.snd f.left p.left
  let fst := pullback.fst f.left p.left
  haveI : Surjective snd := inferInstance
  haveI : LocallyOfFiniteType snd := inferInstance
  haveI : Nonempty P := by
    have hsurj : Function.Surjective snd := (inferInstance : Surjective snd).surj
    obtain ⟨x, _⟩ := hsurj (IsLocalRing.closedPoint ℂ)
    exact ⟨x⟩
  haveI : JacobsonSpace (Spec (CommRingCat.of ℂ)) := inferInstance
  haveI : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace (Y := Spec (CommRingCat.of ℂ)) snd
  obtain ⟨z, -, hz⟩ := nonempty_inter_closedPoints (X := P) (Z := Set.univ)
    Set.univ_nonempty isOpen_univ.isLocallyClosed
  let q : Spec (CommRingCat.of ℂ) ⟶ P :=
    ((pointEquivClosedPoint snd).symm ⟨z, hz⟩).1
  have hq : q ≫ snd = 𝟙 (Spec (CommRingCat.of ℂ)) :=
    ((pointEquivClosedPoint snd).symm ⟨z, hz⟩).2
  have hfst : fst ≫ X.hom = snd := by
    calc fst ≫ X.hom = fst ≫ (f.left ≫ Y.hom) := by rw [f.w]
      _ = (fst ≫ f.left) ≫ Y.hom := (Category.assoc _ _ _).symm
      _ = (snd ≫ p.left) ≫ Y.hom := by rw [pullback.condition]
      _ = snd ≫ (p.left ≫ Y.hom) := Category.assoc _ _ _
      _ = snd := by rw [p.w]; exact Category.comp_id snd
  let q' : Over.mk (𝟙 Sℂ) ⟶ X := Over.homMk (q ≫ fst) (by
    calc (q ≫ fst) ≫ X.hom = q ≫ (fst ≫ X.hom) := Category.assoc _ _ _
      _ = q ≫ snd := by rw [hfst]
      _ = 𝟙 Sℂ := hq)
  refine ⟨q', ?_⟩
  apply Over.OverMorphism.ext
  show (q ≫ fst) ≫ f.left = p.left
  calc (q ≫ fst) ≫ f.left = q ≫ (fst ≫ f.left) := Category.assoc _ _ _
    _ = q ≫ (snd ≫ p.left) := by rw [pullback.condition]
    _ = (q ≫ snd) ≫ p.left := (Category.assoc _ _ _).symm
    _ = p.left := by rw [hq]; exact Category.id_comp p.left

end

end HodgeAtoms
