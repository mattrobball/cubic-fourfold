module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility.api

public section

open CategoryTheory Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

/-- An immersion of complex schemes induces an embedding of complex points. -/
theorem isEmbedding_pointMap_of_isImmersion {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y)
    [IsImmersion f.left] : IsEmbedding (Point.map (R := ℂ) f) := by
  let U := f.left.coborderRange
  let j : X ⟶ ComplexPoint.openScheme Y U := Over.homMk f.left.liftCoborder (by
    change f.left.liftCoborder ≫ (U.ι ≫ Y.hom) = X.hom
    rw [← Category.assoc, Scheme.Hom.liftCoborder_ι]
    exact Over.w f)
  have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion f.left.liftCoborder)
  have hj : j ≫ ComplexPoint.openInclusion Y U = f :=
    Over.OverMorphism.ext (Scheme.Hom.liftCoborder_ι f.left)
  have h := (ComplexPoint.isOpenEmbedding_map_open Y U).isEmbedding.comp
    (ComplexPoint.isEmbedding_map_of_closedImmersion j)
  have h2 : Point.map (ComplexPoint.openInclusion Y U) ∘ Point.map (R := ℂ) j = Point.map f := by
    funext z
    exact (Point.map_comp_apply j _ z).symm.trans (congrArg (fun g => Point.map g z) hj)
  rwa [h2] at h

/-- The complex points of a fibre product embed in the product of the complex points. -/
@[blueprint "complex_points_of_pullback_embedding"]
theorem isEmbedding_point_pair_of_isPullback {Z X Y S : Over (Spec ↧ℂ)} {a : Z ⟶ X} {b : Z ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback a.left b.left f.left g.left) :
    IsEmbedding fun z : Point ℂ Z => (Point.map a z, Point.map b z) := by
  let j : Z ⟶ X ⊗ Y := lift a b
  have hj : IsImmersion j.left := by
    have h1 : j.left = h.isoPullback.hom ≫ pullback.mapDesc f.left g.left S.hom ≫
        (pullback.congrHom (Over.w f) (Over.w g)).hom := by
      refine pullback.hom_ext ?_ ?_
      · refine Eq.trans (congrArg CommaMorphism.left (lift_fst a b)) ?_
        simp
      · refine Eq.trans (congrArg CommaMorphism.left (lift_snd a b)) ?_
        simp
    rw [h1]
    infer_instance
  have h2 := (analyticProductCompatibility X Y).isEmbedding.comp
    (isEmbedding_pointMap_of_isImmersion j)
  have h3 : (analyticProductCompatibility X Y) ∘ Point.map (R := ℂ) j =
      fun z : Point ℂ Z => (Point.map a z, Point.map b z) := by
    funext z
    refine (analyticProductCompatibility_apply X Y _).trans ?_
    refine Prod.ext ?_ ?_
    · exact (Point.map_comp_apply j _ z).symm.trans (congrArg (fun g => Point.map g z) (lift_fst a b))
    · exact (Point.map_comp_apply j _ z).symm.trans (congrArg (fun g => Point.map g z) (lift_snd a b))
  rwa [h3] at h2

/-- Every compatible pair of complex points comes from a complex point of the fibre product. -/
theorem exists_point_of_isPullback {Z X Y S : Over (Spec ↧ℂ)} {a : Z ⟶ X} {b : Z ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback a.left b.left f.left g.left)
    (x : Point ℂ X) (y : Point ℂ Y) (hxy : Point.map f x = Point.map g y) :
    ∃ z : Point ℂ Z, Point.map a z = x ∧ Point.map b z = y := by
  have hl : x.left ≫ f.left = y.left ≫ g.left := congrArg CommaMorphism.left hxy
  refine ⟨Over.homMk (h.lift x.left y.left hl) ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (Over.w x)
    rw [← Over.w a, ← Category.assoc, h.lift_fst]
  · exact Over.OverMorphism.ext (h.lift_fst _ _ _)
  · exact Over.OverMorphism.ext (h.lift_snd _ _ _)

end HodgeAtoms
