module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.refined_gysin_base_change
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.centre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Simultaneous flat change of the immersion and test, with the map of
centres and its flatness supplied by the Cartesian squares. -/
theorem refinedGysin_flat_change_of_ambient {K : Type u} [Field K]
    {Y' Y Z Y₁' Y₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hY₁' : IsSeparatedDMFiniteType Y₁') (hY₁ : IsSeparatedDMFiniteType Y₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (i : StackOver.Hom Y' Y) (i₁ : StackOver.Hom Y₁' Y₁)
    (g : StackOver.Hom Z Y) (g₁ : StackOver.Hom Z₁ Y₁) (d : ℕ)
    (p : StackOver.Hom Z₁ Z)
    (v : StackOver.Hom Y₁ Y) (v' : StackOver.Hom Y₁' Y')
    (hv : IsFlatMorphismDMStacks v.left) (l : ℕ)
    (hl : IsPureRelativeDimensionDMStacks v.left l)
    (hbase : IsTwoCartesian v'.left i₁.left i.left v.left)
    (hg : Nonempty (@Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g₁.left.vcomp v.left) (p.left.vcomp g.left)))
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hi₁ : IsStackRegularClosedImmersionOfCodimension d i₁.left)
    (hp : IsFlatMorphismDMStacks p.left) (n : ℕ) (hn : IsPureRelativeDimensionDMStacks p.left n)
    (a : ℤ) :
    ∃ (q : StackOver.Hom (StackOver.twoFibreProduct g₁ i₁) (StackOver.twoFibreProduct g i))
      (hq : IsFlatMorphismDMStacks q.left) (hqn : IsPureRelativeDimensionDMStacks q.left n),
      IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i₁).left
        (StackOver.twoFibreProductFst g i).left p.left ∧
      (refinedGysin hY₁' hY₁ hZ₁ i₁ g₁ d hi₁ (a + (n : ℤ))).comp
        (rationalChowFlatPullback hZ₁ hZ p hp n hn a) =
      rationalChowReindex (X := (StackOver.twoFibreProduct g₁ i₁).X)
          (show a - (d : ℤ) + n = a + n - d by omega) ∘ₗ
        rationalChowFlatPullback (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ₁ i₁ g₁)
          (twoFibreProduct_dmFiniteType hY' hY hZ i g) q hq n hqn (a - (d : ℤ)) ∘ₗ
        refinedGysin hY' hY hZ i g d hi a := by
  obtain ⟨q, hsq, hsnd⟩ := exists_cartesian_change_of_centre i i₁ g g₁ p v v' hbase hg
  obtain ⟨hq, hqn⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hsq) hp hn
  exact ⟨q, hq, hqn, hsq, refinedGysin_flat_ambient hY' hY hY₁' hY₁ hZ hZ₁ i i₁ g g₁ d
    p q v v' hv l hl hbase hg hsq hsnd hi hi₁ hp n hn hq hqn a⟩

end HodgeAtoms.Stack
