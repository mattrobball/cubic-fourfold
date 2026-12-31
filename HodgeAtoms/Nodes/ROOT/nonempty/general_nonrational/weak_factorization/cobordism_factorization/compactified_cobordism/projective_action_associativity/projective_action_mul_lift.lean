module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Limits

/-!
Multiplication lift factorization for the projective action associativity
law: over any bundle projection, the lift pairing the second projection
with the whiskered projection, precomposed with multiplication in the
group factors, factors through the reassociation inclusion followed by
the pullback map along multiplication.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- For any map `π_over : P_over ⟶ Over.mk p` over `S` (the bundle
projection, as a morphism in `Over S`), the multiplication lift into the
pullback of `π_over.left` along `q` factors as the inclusion into the
pullback along `r ≫ q` followed by the pullback map along multiplication:
precomposing the lift (whose components are the second projection to
`P_over` and `G ◁ π_over`) with `μ[G] ▷ P_over` equals `incl ≫ mapMul`,
where `incl` has components the second projection and `(G ⊗ G) ◁ π_over`,
and `mapMul` has components the identity on `P_over` and the second
projection followed by multiplication `μ[G] ▷ Over.mk p`. The second
component is the whisker exchange law; the first is
`Over.whiskerRight_left_snd`. No projective bundle or sheaf cocycle is
used. -/
@[blueprint "projective_action_mul_lift"]
theorem projectiveActionMulLift
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S)
    {P_over : Over S} (π_over : P_over ⟶ Over.mk p)
    (q : (G ⊗ Over.mk p).left ⟶ X)
    (r : ((G ⊗ G) ⊗ Over.mk p).left ⟶ (G ⊗ Over.mk p).left)
    {liftP : (G ⊗ P_over).left ⟶ Limits.pullback π_over.left q}
    (hlift_fst : liftP ≫ Limits.pullback.fst π_over.left q =
      (Over.forget S).map (snd G P_over))
    (hlift_snd : liftP ≫ Limits.pullback.snd π_over.left q =
      (Over.forget S).map (G ◁ π_over))
    {incl : ((G ⊗ G) ⊗ P_over).left ⟶ Limits.pullback π_over.left (r ≫ q)}
    (hincl_fst : incl ≫ Limits.pullback.fst π_over.left (r ≫ q) =
      (snd (G ⊗ G) P_over).left)
    (hincl_snd : incl ≫ Limits.pullback.snd π_over.left (r ≫ q) =
      ((G ⊗ G) ◁ π_over).left)
    {mapMul : Limits.pullback π_over.left (r ≫ q) ⟶ Limits.pullback π_over.left q}
    (hmap_fst : mapMul ≫ Limits.pullback.fst π_over.left q =
      Limits.pullback.fst π_over.left (r ≫ q))
    (hmap_snd : mapMul ≫ Limits.pullback.snd π_over.left q =
      Limits.pullback.snd π_over.left (r ≫ q) ≫
        (Over.forget S).map (μ[G] ▷ Over.mk p)) :
    (μ[G] ▷ P_over).left ≫ liftP = incl ≫ mapMul := by
  apply Limits.pullback.hom_ext
  · calc ((μ[G] ▷ P_over).left ≫ liftP) ≫ Limits.pullback.fst π_over.left q
        = (μ[G] ▷ P_over).left ≫ (snd G P_over).left := by
          rw [Category.assoc, hlift_fst, Over.forget_map]
      _ = (snd (G ⊗ G) P_over).left := by
          rw [← Over.comp_left]
          exact congrArg Over.Hom.left (whiskerRight_snd (μ[G]) P_over)
      _ = (incl ≫ mapMul) ≫ Limits.pullback.fst π_over.left q := by
          rw [Category.assoc, hmap_fst, hincl_fst]
  · calc ((μ[G] ▷ P_over).left ≫ liftP) ≫ Limits.pullback.snd π_over.left q
        = (μ[G] ▷ P_over).left ≫ (G ◁ π_over).left := by
          rw [Category.assoc, hlift_snd, Over.forget_map]
      _ = ((G ⊗ G) ◁ π_over).left ≫
            (Over.forget S).map (μ[G] ▷ Over.mk p) := by
          rw [Over.forget_map]
          have hexch := congrArg
            (fun f : (G ⊗ G) ⊗ P_over ⟶ G ⊗ Over.mk p => f.left)
            (whisker_exchange (μ[G]) π_over).symm
          simpa only [Over.comp_left] using hexch
      _ = (incl ≫ mapMul) ≫ Limits.pullback.snd π_over.left q := by
          rw [Category.assoc, hmap_snd, ← Category.assoc, hincl_snd]

end HodgeAtoms
