module

public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
import all HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

theorem hasDimensionAt_def {S : Scheme.{u}} (𝒳 : StackOver S) (x : GeometricPoint 𝒳.X) (d : ℤ) :
    HasDimensionAt 𝒳 x d =
      ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
        (_ : LocallyOfFiniteType (𝒳.atlasStr A))
        (u : Spec (CommRingCat.of x.K) ⟶ A.U)
        (φ : (A.map.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U)
              (op (Spec (CommRingCat.of x.K)))).symm u) ≅
          (x.point.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of x.K)))
              (op (Spec (CommRingCat.of x.K)))).symm (𝟙 _)))
        (R : SpaceRep A.map x.point) (ξ : R.space.obj (op (Spec (CommRingCat.of x.K))))
        (_ : Nonempty ((R.equiv (op (Spec (CommRingCat.of x.K)))).obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := R.space)
              (op (Spec (CommRingCat.of x.K)))).symm ξ) ≅
          { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U)
              (op (Spec (CommRingCat.of x.K)))).symm u,
            snd := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of x.K)))
              (op (Spec (CommRingCat.of x.K)))).symm (𝟙 _), iso := φ }))
        (a b : ℕ),
        TauCeti.topologicalKrullDimAt A.U (u.base (IsLocalRing.closedPoint x.K)) =
            ((a : ℕ∞) : WithBot ℕ∞) ∧
          HasSpaceDimensionAt R.space (Points.mk ⟨Spec (CommRingCat.of x.K),
            IsSpecOfField.ofSpec (CommRingCat.of x.K) (Field.toIsField x.K), ξ⟩) b ∧
          (a : ℤ) - b = d := by
  rfl

end HodgeAtoms.Stack
