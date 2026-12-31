module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_approximation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_approximation

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- What it means that a family has approximations by schemes. -/
theorem hasSchemeApproximations_iff {K : Type} [Field K] {T B : StackOver (Spec (CommRingCat.of K))}
    (ρ : StackOver.Hom T B) : HasSchemeApproximations ρ ↔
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
            (rationalChowFlatPullback hM' hM (StackOver.twoFibreProductFst g q) flat n rel d) :=
  Iff.rfl

end HodgeAtoms.Stack
