module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A Cartesian change of the centre induces a parameter-preserving map of deformations whose
projection square is 2-Cartesian when the test map is flat; it is then flat of the same pure
relative dimension. -/
theorem exists_deformation_baseChange_flat {K : Type u} [Field K]
    {W W₁ Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (p : StackOver.Hom Z₁ Z) (q : StackOver.Hom W₁ W)
    (sq : IsTwoCartesian q.left w₁.left w.left p.left)
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (hD : IsSeparatedDMFiniteType D.total) (hD₁ : IsSeparatedDMFiniteType D₁.total)
    (hp : IsFlatMorphismDMStacks p.left) {n : ℕ}
    (hn : IsPureRelativeDimensionDMStacks p.left n) :
    ∃ m : StackOver.Hom D₁.total D.total,
      m.left.vcomp D.parameter = D₁.parameter ∧
      IsTwoCartesian m.left D₁.projection.left D.projection.left p.left ∧
      IsFlatMorphismDMStacks m.left ∧ IsPureRelativeDimensionDMStacks m.left n := by
  obtain ⟨m, hmpar, -, -, -, hmsq⟩ :=
    stackDeformation_baseChange p q sq D D₁ hZ hZ₁ hD hD₁
  have hsq := hmsq hp
  have hflat := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hsq) hp hn
  exact ⟨m, hmpar, hsq, hflat.1, hflat.2⟩

end HodgeAtoms.Stack
