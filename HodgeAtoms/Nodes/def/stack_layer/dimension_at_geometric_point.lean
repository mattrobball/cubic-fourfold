module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # The dimension of a stack over `S` at a geometric point

For a stack `𝒳` over a scheme `S` (any scheme, any universe), a geometric point `x` of `𝒳` and an
integer `d`: `dim_x(𝒳) = d`, measured on a smooth atlas `U → 𝒳` with `U` locally of finite type
over `S`, as `dim_u(U) - dim_ξ(U_x)` (Stacks Project, tag 0DRE).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- `dim_x(𝒳) = d` for a stack `𝒳` over `S` and a geometric point `x : h_{Spec K} ⟶ 𝒳`: there are a
smooth atlas `p : h_U ⟶ 𝒳` with `U` locally of finite type over `S` (structure map: the image of
`𝟙_U` under `p` followed by `𝒳 ⟶ h_S`), a lift `u : Spec K ⟶ U` of `x` with `φ : p(u) ≅ x`, an
algebraic space `R` representing the fibre `U_x = h_U ×_𝒳 h_{Spec K}` and a point `ξ ∈ R(Spec K)`
corresponding to `(u, id, φ)`, and natural numbers `a, b` with `dim_u(U) = a` (local dimension of
the topological space of `U` at the image of the closed point), `dim_ξ(U_x) = b`
(`HasSpaceDimensionAt`, étale-locally) and `a - b = d`. -/
@[blueprint "def.stack_layer.dimension_at_geometric_point"]
def HasDimensionAt {S : Scheme.{u}} (𝒳 : StackOver S) (x : GeometricPoint 𝒳.X) (d : ℤ) : Prop :=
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
      (a : ℤ) - b = d

end HodgeAtoms.Stack
