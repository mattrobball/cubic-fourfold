module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- **Approximation of a family by schemes.** For every map `g : M ⟶ B` there are a smooth separated
scheme `P` of finite type and a flat map `P ⟶ B` such that the pullback of the family `ρ : T ⟶ B` to
`P` is a scheme, and flat pullback of rational Chow classes from `M` to `M ×_B P` is injective in every
degree. Projective families over quotients of schemes by linear groups have this property: take for
`P` a large open part of a vector bundle on which the group acts freely. -/
def HasSchemeApproximations {K : Type} [Field K] {T B : StackOver (Spec (CommRingCat.of K))}
    (ρ : StackOver.Hom T B) : Prop :=
  ∀ (M : StackOver (Spec (CommRingCat.of K))) (hM : IsSeparatedDMFiniteType M)
    (g : StackOver.Hom M B),
    ∃ (P : Over (Spec (CommRingCat.of K))) (n : ℕ) (q : StackOver.Hom (schemeOverStack P) B),
      (Smooth P.hom ∧ IsSeparated P.hom ∧ QuasiCompact P.hom) ∧
      (IsFlatMorphismDMStacks q.left ∧ IsPureRelativeDimensionDMStacks q.left n) ∧
      (∃ (Q : Over (Spec (CommRingCat.of K))) (u : StackOver.Hom (schemeOverStack Q) T)
        (v : StackOver.Hom (schemeOverStack Q) (schemeOverStack P)),
        IsTwoCartesian u.left v.left ρ.left q.left) ∧
      ∃ (hM' : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g q))
        (flat : IsFlatMorphismDMStacks (StackOver.twoFibreProductFst g q).left)
        (rel : IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst g q).left n),
        ∀ d : ℤ, Function.Injective
          (rationalChowFlatPullback hM' hM (StackOver.twoFibreProductFst g q) flat n rel d)

end HodgeAtoms.Stack
