module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand
public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The two inclusions of a direct sum, followed by an isomorphism to an
object, have retractions that split the object. -/
theorem bigJFixed_sum_split {C : Type*} [Category* C] [Preadditive C] {A B G : C}
    [HasBinaryBiproduct A B] (s : A ⊞ B ≅ G) :
    ∃ (p : G ⟶ A) (q : G ⟶ B),
      (biprod.inl ≫ s.hom) ≫ p = 𝟙 A ∧ (biprod.inr ≫ s.hom) ≫ q = 𝟙 B ∧
      (biprod.inl ≫ s.hom) ≫ q = 0 ∧ (biprod.inr ≫ s.hom) ≫ p = 0 ∧
      p ≫ biprod.inl ≫ s.hom + q ≫ biprod.inr ≫ s.hom = 𝟙 G := by
  refine ⟨s.inv ≫ biprod.fst, s.inv ≫ biprod.snd, by simp, by simp, by simp, by simp, ?_⟩
  rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc biprod.fst,
    ← Category.assoc biprod.snd, ← Preadditive.add_comp, biprod.total, Category.id_comp,
    Iso.inv_hom_id]

/-- Two summands of a relative obstruction theory `G` that together make up
all of `G`: the two arrows have retractions, the mixed composites vanish, and
the two projectors add up to the identity. -/
structure TheorySummand.IsSum {X A Y B P D : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hA : IsAlgebraicStack A}
    {hY : IsDeligneMumford Y} {hB : IsAlgebraicStack B}
    {hP : IsDeligneMumford P} {hD : IsAlgebraicStack D}
    {i : X.toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    {j : Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {k : P.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {E : RelativePerfectObstructionTheory i hX hA}
    {F : RelativePerfectObstructionTheory j hY hB}
    {G : RelativePerfectObstructionTheory k hP hD}
    {x : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {y : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (L : TheorySummand E G x) (R : TheorySummand F G y) : Prop where
  split : ∃ (p : Q.obj G.resolution ⟶ (dmStackDerivedPullback x hX hP).obj (Q.obj E.resolution))
      (q : Q.obj G.resolution ⟶ (dmStackDerivedPullback y hY hP).obj (Q.obj F.resolution)),
      L.arrow ≫ p = 𝟙 _ ∧ R.arrow ≫ q = 𝟙 _ ∧ L.arrow ≫ q = 0 ∧ R.arrow ≫ p = 0 ∧
      p ≫ L.arrow + q ≫ R.arrow = 𝟙 _

end HodgeAtoms.Stack
