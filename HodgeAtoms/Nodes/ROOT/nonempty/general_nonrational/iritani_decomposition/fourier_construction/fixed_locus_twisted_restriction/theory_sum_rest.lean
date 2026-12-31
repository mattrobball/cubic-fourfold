module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_sum
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_sum_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_product_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Two summands that make up a relative obstruction theory `G`, each with its complex
split into a first part and a rest: the complex of `G` is the direct sum of the two pulled
back first parts and the two pulled back rests, and on each of these two sums the map of `G`
is the pair of the pulled back restrictions followed by the cotangent comparison maps of the
two summands. -/
theorem TheorySummand.IsSum.exists_rest_decomposition {X A Y B P D : StackInGroupoids.{0}}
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
    {L : TheorySummand E G x} {R : TheorySummand F G y} (h : L.IsSum R)
    {V₁ M₁ : D[X]} {V₂ M₂ : D[Y]}
    (k₁ : V₁ ⊞ M₁ ≅ Q.obj E.resolution) (k₂ : V₂ ⊞ M₂ ≅ Q.obj F.resolution) :
    ∃ iso : ((dmStackDerivedPullback x hX hP).obj V₁ ⊞ (dmStackDerivedPullback y hY hP).obj V₂) ⊞
        ((dmStackDerivedPullback x hX hP).obj M₁ ⊞ (dmStackDerivedPullback y hY hP).obj M₂) ≅
        Q.obj G.resolution,
      biprod.inl ≫ iso.hom ≫ G.morphism = biprod.desc
        ((dmStackDerivedPullback x hX hP).map (biprod.inl ≫ k₁.hom ≫ E.morphism) ≫
          (RelativeDmCotangentDescent hX hP hA hD i k x L.base L.cell
            E.presentation G.presentation).val)
        ((dmStackDerivedPullback y hY hP).map (biprod.inl ≫ k₂.hom ≫ F.morphism) ≫
          (RelativeDmCotangentDescent hY hP hB hD j k y R.base R.cell
            F.presentation G.presentation).val) ∧
      biprod.inr ≫ iso.hom ≫ G.morphism = biprod.desc
        ((dmStackDerivedPullback x hX hP).map (biprod.inr ≫ k₁.hom ≫ E.morphism) ≫
          (RelativeDmCotangentDescent hX hP hA hD i k x L.base L.cell
            E.presentation G.presentation).val)
        ((dmStackDerivedPullback y hY hP).map (biprod.inr ≫ k₂.hom ≫ F.morphism) ≫
          (RelativeDmCotangentDescent hY hP hB hD j k y R.base R.cell
            F.presentation G.presentation).val) := by
  obtain ⟨p, q, h₁, h₂, h₃, h₄, h₅⟩ := h.split
  obtain ⟨e, he⟩ := bigJFixed_sum_iso h₁ h₂ h₃ h₄ h₅
  have hx := dmStackDerivedPullback_additive x hX hP
  have hy := dmStackDerivedPullback_additive y hY hP
  have hs : e.hom ≫ G.morphism = biprod.desc
      ((dmStackDerivedPullback x hX hP).map E.morphism ≫
        (RelativeDmCotangentDescent hX hP hA hD i k x L.base L.cell
          E.presentation G.presentation).val)
      ((dmStackDerivedPullback y hY hP).map F.morphism ≫
        (RelativeDmCotangentDescent hY hP hB hD j k y R.base R.cell
          F.presentation G.presentation).val) := by
    rw [he, ← L.arrow_morphism, ← R.arrow_morphism]
    apply biprod.hom_ext' <;> simp
  exact bigJFixed_augmented_product_iso (dmStackDerivedPullback x hX hP)
    (dmStackDerivedPullback y hY hP) k₁ k₂ e E.morphism F.morphism _ _ G.morphism hs

end HodgeAtoms.Stack
