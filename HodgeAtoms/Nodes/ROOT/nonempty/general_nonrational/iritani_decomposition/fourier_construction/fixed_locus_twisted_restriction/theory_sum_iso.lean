module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_sum
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans ZeroObject

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

/-- Two maps into an object, with retractions that split the object, give an
isomorphism from the direct sum of their sources. -/
theorem bigJFixed_sum_iso {C : Type*} [Category* C] [Preadditive C] {A B G : C}
    [HasBinaryBiproduct A B] {a : A ⟶ G} {b : B ⟶ G} {p : G ⟶ A} {q : G ⟶ B}
    (h₁ : a ≫ p = 𝟙 A) (h₂ : b ≫ q = 𝟙 B) (h₃ : a ≫ q = 0) (h₄ : b ≫ p = 0)
    (h₅ : p ≫ a + q ≫ b = 𝟙 G) : ∃ e : A ⊞ B ≅ G, e.hom = biprod.desc a b := by
  refine ⟨⟨biprod.desc a b, biprod.lift p q, ?_, ?_⟩, rfl⟩
  · apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [h₁]
      · simp [h₃]
    · apply biprod.hom_ext
      · simp [h₄]
      · simp [h₂]
  · rw [biprod.lift_desc]
    exact h₅

/-- Two summands that make up a relative obstruction theory `G` decompose its
complex: the direct sum of the two pulled back complexes, with a zero rest, is
isomorphic to the complex of `G`, and on the direct sum the map of `G` is the pair
of the two summand arrows followed by the map of `G`. -/
theorem TheorySummand.IsSum.exists_decomposition {X A Y B P D : StackInGroupoids.{0}}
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
    {L : TheorySummand E G x} {R : TheorySummand F G y} (h : L.IsSum R) :
    ∃ e : ((dmStackDerivedPullback x hX hP).obj (Q.obj E.resolution) ⊞
        (dmStackDerivedPullback y hY hP).obj (Q.obj F.resolution)) ⊞
        (0 : DerivedCategory (DifferentialStackModules P)) ≅ Q.obj G.resolution,
      biprod.inl ≫ e.hom ≫ G.morphism =
        biprod.desc (L.arrow ≫ G.morphism) (R.arrow ≫ G.morphism) := by
  obtain ⟨p, q, h₁, h₂, h₃, h₄, h₅⟩ := h.split
  obtain ⟨e, he⟩ := bigJFixed_sum_iso h₁ h₂ h₃ h₄ h₅
  refine ⟨(isoBiprodZero (isZero_zero _)).symm ≪≫ e, ?_⟩
  apply biprod.hom_ext' <;> simp [he]

end HodgeAtoms.Stack
