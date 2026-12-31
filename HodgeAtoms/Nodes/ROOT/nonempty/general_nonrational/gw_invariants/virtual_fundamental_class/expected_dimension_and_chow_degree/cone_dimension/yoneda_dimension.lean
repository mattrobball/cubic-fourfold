module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.AlgebraicGeometry.ResidueField

/-! # Dimension of a represented presheaf at a field-valued point

The local dimension of the functor of points of a scheme `S`, at the point given by a
field-valued point `x : Spec K ⟶ S`, is the local Krull dimension of `S` at the image of the
closed point of `Spec K`. -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The point of `|h_S|` represented by a field-valued point `x : Spec K ⟶ S` is the scheme point
at `x (closedPoint K)`. -/
theorem points_mk_spec_eq_schemePoint {S : Scheme.{u}} {K : Type u} [Field K]
    (x : Spec (CommRingCat.of K) ⟶ S) :
    Points.mk (F := yoneda.obj S)
        ⟨Spec (CommRingCat.of K),
          IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), x⟩ =
      schemePoint S (x (IsLocalRing.closedPoint K)) := by
  apply Points.sound
  refine ⟨Spec (CommRingCat.of K),
    IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K),
    𝟙 _, Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo x)),
    ?_⟩
  change 𝟙 _ ≫ x = Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo x)) ≫
    S.fromSpecResidueField (x (IsLocalRing.closedPoint K))
  rw [Category.id_comp]
  exact (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S x).symm

/-- The local dimension of the functor of points `h_S` at a field-valued point equals the local
Krull dimension of `S` at the image of its closed point. -/
theorem hasSpaceDimensionAt_yoneda {S : Scheme.{u}} {K : Type u} [Field K]
    (x : Spec (CommRingCat.of K) ⟶ S) {b : ℕ}
    (h : TauCeti.topologicalKrullDimAt S (x (IsLocalRing.closedPoint K)) =
      ((b : ℕ∞) : WithBot ℕ∞)) :
    HasSpaceDimensionAt (yoneda.obj S)
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), x⟩) b := by
  refine ⟨⟨S, 𝟙 (yoneda.obj S), EtaleAtlas.of_isIso _⟩, x (IsLocalRing.closedPoint K), ?_, h⟩
  rw [pointsMap_id, points_mk_spec_eq_schemePoint]

end HodgeAtoms.Stack
