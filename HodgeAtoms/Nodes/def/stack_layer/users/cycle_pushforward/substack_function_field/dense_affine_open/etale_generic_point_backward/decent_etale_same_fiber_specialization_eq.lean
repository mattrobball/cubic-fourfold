module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.AlgebraicGeometry.Cover.Open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_etale_affine_chart_point_fiber_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_generic_point_backward.etale_finite_affine_fiber_specialization_eq
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A representable étale morphism to a decent algebraic space has no distinct comparable
points in a single fiber. -/
@[blueprint "decent_etale_same_fiber_specialization_eq"]
theorem decentEtale_sameFiber_specialization_eq (M : AlgSpace.{u})
    (hDecent : decentAlgebraicSpace M) (W : Scheme.{u})
    (a : yoneda.obj W ⟶ M.obj) (ha : MorphismProperty.presheaf @Etale a)
    {z y : W} (hzy : z ⤳ y)
    (hMap : Points.map a (schemePoint W z) = Points.map a (schemePoint W y)) : z = y := by
  classical
  let 𝒰 := W.affineOpenCover
  let i := 𝒰.openCover.idx y
  let U := 𝒰.openCover.X i
  let j := 𝒰.openCover.f i
  have hU_aff : IsAffine U := Scheme.isAffine_affineOpenCover W 𝒰 i
  have hj_open : IsOpenImmersion j := inferInstance
  obtain ⟨yU, hyU⟩ := 𝒰.openCover.covers y
  have hj_etale : Etale j := by infer_instance
  have hj_presheaf : MorphismProperty.presheaf @Etale (yoneda.map j) := by
    apply MorphismProperty.relative.of_exists
    intro T g
    obtain ⟨k, rfl⟩ := yoneda.map_surjective g
    refine ⟨Limits.pullback j k, yoneda.map (Limits.pullback.fst j k),
      Limits.pullback.snd j k, ?_, ?_⟩
    · exact (IsPullback.of_hasPullback j k).map yoneda
    · exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback j k) hj_etale
  let aU := yoneda.map j ≫ a
  letI : MorphismProperty.IsMultiplicative (MorphismProperty.presheaf @Etale) :=
    MorphismProperty.relative_isMultiplicative (P := @Etale) (F := yoneda)
  have haU : MorphismProperty.presheaf @Etale aU :=
    MorphismProperty.comp_mem _ _ _ hj_presheaf ha
  let x := Points.map a (schemePoint W y)
  have hfinite : {v : U | Points.map aU (schemePoint U v) = x}.Finite := by
    letI : CompactSpace U := by infer_instance
    exact decent_etale_affine_chart_point_fiber_finite M hDecent U aU haU
      U hU_aff (𝟙 U) (by infer_instance) x
  exact etaleFiniteAffineFiber_specialization_eq a ha hzy hMap j hU_aff hj_open
    ⟨yU, hyU⟩ (by simpa [aU, x] using hfinite)

end HodgeAtoms.Stack
