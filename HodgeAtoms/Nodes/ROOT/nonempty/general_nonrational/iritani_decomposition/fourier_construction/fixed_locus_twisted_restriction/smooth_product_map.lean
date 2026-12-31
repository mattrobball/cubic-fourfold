module
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms

/-- The product of two smooth evaluation maps has the sum relative dimension. -/
theorem bigJFixed_smooth_product_map {S : Scheme.{0}} {L R Y : Over S}
    (a : L ⟶ Y) (b : R ⟶ Y) {l m : ℕ}
    [SmoothOfRelativeDimension l a.left] [SmoothOfRelativeDimension m b.left] :
    SmoothOfRelativeDimension (l+m)
      (pullback.map L.hom R.hom Y.hom Y.hom a.left b.left (𝟙 S)
        (by simp) (by simp)) := by
  let p := pullback.map L.hom R.hom Y.hom R.hom a.left (𝟙 _) (𝟙 S) (by simp) (by simp)
  let q := pullback.map Y.hom R.hom Y.hom Y.hom (𝟙 _) b.left (𝟙 S) (by simp) (by simp)
  have hp : IsPullback p (pullback.fst L.hom R.hom) (pullback.fst Y.hom R.hom) a.left :=
    IsPullback.pullback_map_fst (by simp) (IsPullback.id_vert R.hom)
  have hq : IsPullback q (pullback.snd Y.hom R.hom) (pullback.snd Y.hom Y.hom) b.left := by
    refine .of_right (h₁₂ := pullback.fst Y.hom Y.hom) ?_ (by simp [q])
      (IsPullback.of_hasPullback Y.hom Y.hom)
    simpa [q] using IsPullback.of_hasPullback Y.hom R.hom
  have : SmoothOfRelativeDimension l p :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := l)).of_isPullback hp.flip inferInstance
  have : SmoothOfRelativeDimension m q :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := m)).of_isPullback hq.flip inferInstance
  have he : pullback.map L.hom R.hom Y.hom Y.hom a.left b.left (𝟙 S) (by simp) (by simp) = p ≫ q := by
    apply pullback.hom_ext <;> simp [p, q]
  rw [he]
  exact smoothOfRelativeDimension_comp l m p q

end HodgeAtoms
