module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_split_obstruction_restriction
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.is_split_obstruction_restriction

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {W M B B' : StackInGroupoids.{0}} (hW : IsDeligneMumford W) (hM : IsDeligneMumford M)
  (hB : IsAlgebraicStack B) (hB' : IsAlgebraicStack B') (w : StackInGroupoids.Hom W M) (p : StackInGroupoids.Hom M B)
  (q : StackInGroupoids.Hom W B') (r : StackInGroupoids.Hom B' B)
  (e : (w ≫ p : W.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ q ≫ r)
  (E : RelativePerfectObstructionTheory p hM hB) (E' : RelativePerfectObstructionTheory q hW hB')
  (P₀ P₁ : DifferentialStackModules W)

/-- The defining property of a split restriction of an obstruction theory. -/
theorem isSplitObstructionRestriction_iff :
    IsSplitObstructionRestriction hW hM hB hB' w p q r e E E' P₀ P₁ ↔
  ∃ (K : DerivedCategory (DifferentialStackModules W)) (u : dmDegreeZero P₀ ⟶ K)
    (v : K ⟶ (dmDegreeZero P₁)⟦(1 : ℤ)⟧)
    (d : (dmDegreeZero P₁)⟦(1 : ℤ)⟧ ⟶ (dmDegreeZero P₀)⟦(1 : ℤ)⟧)
    (_ : Triangle.mk u v d ∈ distTriang _)
    (σ : (DerivedCategory.Q.obj E'.resolution : DerivedCategory (DifferentialStackModules W)) ⊞ K ≅
      (dmStackDerivedPullback w hM hW).obj (DerivedCategory.Q.obj E.resolution)),
    σ.hom ≫ (dmStackDerivedPullback w hM hW).map E.morphism ≫
        (RelativeDmCotangentDescent hM hW hB hB' p q w r e
          E.presentation E'.presentation).val ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
      biprod.desc (E'.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _) 0 :=
  Iff.rfl

end HodgeAtoms
