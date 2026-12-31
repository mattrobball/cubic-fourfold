module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.CategoryTheory.MorphismProperty.Limits

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms

/-- Over an algebraically closed field `K`, a surjective morphism locally of finite type of
`K`-schemes is surjective on `K`-points. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.proper_analytic_points_compact.proper_compactness_cover_descent.surjective_complex_points"]
theorem surjective_complex_points
    {K : Type} [Field K] [IsAlgClosed K]
    (X Y : Over (Spec ↧K)) (f : X ⟶ Y)
    (hlft : LocallyOfFiniteType f.left) (hsurjective : Surjective f.left) :
    Function.Surjective (Point.map f) := by
  intro y
  haveI : LocallyOfFiniteType f.left := hlft
  haveI : Surjective f.left := hsurjective
  let F := pullback f.left y.left
  let p : F ⟶ Spec ↧K := pullback.snd f.left y.left
  haveI : LocallyOfFiniteType p := inferInstance
  haveI : Surjective p := inferInstance
  letI : JacobsonSpace F := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨z, _⟩ := p.surjective (IsLocalRing.closedPoint K)
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set F))
    ⟨z, Set.mem_univ z⟩ isOpen_univ.isLocallyClosed
  have hxClosed : IsClosed ({x} : Set F) := mem_closedPoints_iff.mp hx
  let s := pointOfClosedPoint p x hxClosed
  let b : Spec ↧K ⟶ X.left := s ≫ pullback.fst f.left y.left
  have hb : b ≫ f.left = y.left := by
    change (s ≫ pullback.fst f.left y.left) ≫ f.left = y.left
    rw [Category.assoc, pullback.condition]
    exact pointOfClosedPoint_comp_assoc p x hxClosed y.left
  have hbOver : b ≫ X.hom = 𝟙 (Spec ↧K) := by
    calc
      b ≫ X.hom = b ≫ (f.left ≫ Y.hom) := by rw [← Over.w f]
      _ = (b ≫ f.left) ≫ Y.hom := by simp only [Category.assoc]
      _ = y.left ≫ Y.hom := by rw [hb]
      _ = 𝟙 (Spec ↧K) := Over.w y
  let bOver : Point K X := Over.homMk b hbOver
  refine ⟨bOver, ?_⟩
  rw [Point.map.eq_def]
  apply Over.OverMorphism.ext
  simpa only [Over.comp_left, bOver, Over.homMk_left] using hb

end HodgeAtoms
