module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A dominant proper morphism between integral projective varieties over `ℂ` is surjective
on complex points. -/
@[blueprint "dominant_graph_resolution.surjective"]
theorem dominantProperSurjectivePoints
    (X Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [IsProjective X.hom] [IsProjective Y.hom]
    (p : X ⟶ Y) [IsDominant p.left] [IsProper p.left] :
    Function.Surjective (Point.continuousMap p) := by
  intro y
  have h1 : Function.Surjective p.left := by
    have hclosed : IsClosedMap p.left := Scheme.Hom.isClosedMap p.left
    have hrange : IsClosed (Set.range p.left) := hclosed.isClosed_range
    have hsurj : AlgebraicGeometry.Surjective p.left :=
      surjective_of_isDominant_of_isClosed_range p.left hrange
    exact hsurj.surj
  have h2 : ∃ x : AlgebraicGeometry.Point ℂ X, Point.map p x = y := by
    let y₀ : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
    obtain ⟨b, hb⟩ := h1 (y.left y₀)
    let F : Scheme := CategoryTheory.Limits.pullback p.left y.left
    let : IsProper p.left := inferInstance
    let : IsProper (CategoryTheory.Limits.pullback.snd p.left y.left) := inferInstance
    let : LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd p.left y.left) :=
      inferInstance
    let : JacobsonSpace (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left.carrier := by
      change JacobsonSpace (Spec (CommRingCat.of ℂ)).carrier
      infer_instance
    let : JacobsonSpace F.carrier :=
      LocallyOfFiniteType.jacobsonSpace (CategoryTheory.Limits.pullback.snd p.left y.left)
    obtain ⟨z₀, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := p.left) (g := y.left) b y₀ hb
    obtain ⟨z, hz⟩ := nonempty_inter_closedPoints
      (Z := (Set.univ : Set F.carrier)) ⟨z₀, Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
    have hclosed : IsClosed ({z} : Set F.carrier) := hz.2
    let q := (pointEquivClosedPoint (CategoryTheory.Limits.pullback.snd p.left y.left)).symm
      ⟨z, hclosed⟩
    refine ⟨Over.homMk (q.1 ≫ CategoryTheory.Limits.pullback.fst p.left y.left) ?_, ?_⟩
    · change q.1 ≫ CategoryTheory.Limits.pullback.fst p.left y.left ≫ X.hom = 𝟙 _
      calc
        q.1 ≫ CategoryTheory.Limits.pullback.fst p.left y.left ≫ X.hom =
            q.1 ≫ CategoryTheory.Limits.pullback.fst p.left y.left ≫ p.left ≫ Y.hom := by
          rw [← p.w]
        _ = q.1 ≫ CategoryTheory.Limits.pullback.snd p.left y.left ≫ y.left ≫ Y.hom := by
          simpa only [Category.assoc] using
            congrArg (fun f => q.1 ≫ f ≫ Y.hom) CategoryTheory.Limits.pullback.condition
        _ = 𝟙 _ := by
          calc
            q.1 ≫ CategoryTheory.Limits.pullback.snd p.left y.left ≫ y.left ≫ Y.hom =
                𝟙 _ ≫ y.left ≫ Y.hom := congrArg (fun f => f ≫ y.left ≫ Y.hom) q.2
            _ = 𝟙 _ := by simp [y.w]
    · apply Over.OverMorphism.ext
      change q.1 ≫ CategoryTheory.Limits.pullback.fst p.left y.left ≫ p.left = y.left
      calc
        q.1 ≫ CategoryTheory.Limits.pullback.fst p.left y.left ≫ p.left =
            q.1 ≫ CategoryTheory.Limits.pullback.snd p.left y.left ≫ y.left := by
          simpa only [Category.assoc] using
            congrArg (fun f => q.1 ≫ f) CategoryTheory.Limits.pullback.condition
        _ = y.left := by simpa using congrArg (fun f => f ≫ y.left) q.2
  obtain ⟨x, hx⟩ := h2
  exact ⟨x, hx⟩

end HodgeAtoms
