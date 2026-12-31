module
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms

/-- For any two product presentations, a map inducing smooth maps on
the factors is smooth of the sum relative dimension. -/
theorem bigJFixed_product_smooth {S : Scheme} {X Y Z X' Y' Z' : Over S}
    {p : Z ⟶ X} {q : Z ⟶ Y} {p' : Z' ⟶ X'} {q' : Z' ⟶ Y'}
    (h : IsPullback p.left q.left X.hom Y.hom)
    (h' : IsPullback p'.left q'.left X'.hom Y'.hom)
    (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z')
    (hp : k.left ≫ p'.left = p.left ≫ f.left)
    (hq : k.left ≫ q'.left = q.left ≫ g.left)
    {a b : ℕ} [SmoothOfRelativeDimension a f.left] [SmoothOfRelativeDimension b g.left] :
    SmoothOfRelativeDimension (a+b) k.left := by
  let l := pullback.lift (p.left ≫ f.left) q.left
    (show (p.left ≫ f.left) ≫ X'.hom = q.left ≫ Y.hom by rw [Category.assoc,Over.w,h.w])
  let r := h'.lift (pullback.fst X'.hom Y.hom) (pullback.snd X'.hom Y.hom ≫ g.left)
    (by rw [Category.assoc,Over.w,pullback.condition])
  have hl : IsPullback l p.left (pullback.fst X'.hom Y.hom) f.left := by
    refine .of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback X'.hom Y.hom).flip
    unfold l
    rw [pullback.lift_snd,Over.w]
    exact h.flip
  have hr : IsPullback r (pullback.snd X'.hom Y.hom) q'.left g.left := by
    refine .of_right ?_ (h'.lift_snd _ _ _) h'
    unfold r
    rw [h'.lift_fst,Over.w]
    exact IsPullback.of_hasPullback _ _
  have : SmoothOfRelativeDimension a l :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := a)).of_isPullback hl.flip inferInstance
  have : SmoothOfRelativeDimension b r :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := b)).of_isPullback hr.flip inferInstance
  have e : k.left = l ≫ r := by
    apply h'.hom_ext
    · unfold l r
      rw [hp,Category.assoc,h'.lift_fst,pullback.lift_fst]
    · unfold l r
      rw [hq,Category.assoc,h'.lift_snd,← Category.assoc,pullback.lift_snd]
  rw [e]
  exact smoothOfRelativeDimension_comp a b l r
end HodgeAtoms
