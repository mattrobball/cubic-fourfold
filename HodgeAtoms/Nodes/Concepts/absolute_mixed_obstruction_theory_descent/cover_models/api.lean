module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.model

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover_models
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover_models
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.model
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.common

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {X Y Z B C D : StackOver S}
    {p : StackOver.Hom X B} {q : StackOver.Hom Y C} {t : StackOver.Hom Z D}
    {hX : IsDeligneMumford X.X} {hY : IsDeligneMumford Y.X}
    {hB : IsAlgebraicStack B.X} {hC : IsAlgebraicStack C.X}
    {U V W : StackInGroupoids.{0}} {s : StackInGroupoids.Hom U X.X}
    {r : StackInGroupoids.Hom V Y.X}
    (N : AbsoluteMixedStageModel p.left hX hB s)
    (M : AbsoluteMixedStageModel q.left hY hC r)
    (hZ : IsDeligneMumford Z.X) (hD : IsAlgebraicStack D.X)
    (g : StackOver.Hom Z X) (i : StackOver.Hom D B)
    (f : StackOver.Hom Z Y) (l : StackOver.Hom D C)
    (e : (g.left ≫ p.left : Z.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      t.left ≫ i.left)
    (d : (f.left ≫ q.left : Z.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅
      t.left ≫ l.left)
    (π : StackInGroupoids.Hom W Z.X) (hW : IsDeligneMumford W)

/-- Agreement of the specified arrows on a common cover implies agreement
for any two realizations when pullback detects maps to the cotangent complex. -/
theorem hasPresentedCommonComparison_of_cover
    (h : AbsoluteMixedStageModel.onCommonCover (p := p) (q := q) (t := t)
      N M hZ hD g i f l e d π hW)
    (inj : ∀ (P : RelativeDmCotangentPresentation t.left)
      (A : DerivedCategory (DifferentialStackModules Z.X)),
      Function.Injective (fun φ : A ⟶ P.cotangentObject hZ hD =>
        (dmStackDerivedPullback π hZ hW).map φ))
    (R : RelativePerfectObstructionTheory p.left hX hB)
    (F : RelativePerfectObstructionTheory q.left hY hC)
    (hR : N.realizes R) (hF : M.realizes F) :
    RelativePerfectObstructionTheory.HasPresentedCommonComparison
      (p := p) (q := q) (t := t) R F hZ hD g i f l e d := by
  obtain ⟨ψ, h₀, h₁, hψ, rfl⟩ := hR
  obtain ⟨φ, k₀, k₁, hφ, rfl⟩ := hF
  obtain ⟨P, j, u, v, α, β, hj, hw⟩ := h
  refine ⟨P, j, hj, inj P _ ?_⟩
  rw [← hψ, ← hφ, coveredArrowOnSquare_map, coveredArrowOnSquare_map] at hw
  simp only [Functor.map_comp]
  exact hw

end HodgeAtoms
