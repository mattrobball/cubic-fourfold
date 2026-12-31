module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory_homology
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_square

public section
open CategoryTheory Limits Pretriangulated TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
attribute [local instance] smallEtaleHasDerivedCategory

/-- Keep the chosen source and both maps of a distinguished obstruction square
when completing it to the absolute theory. -/
theorem stableMapAbsolute_of_fibreSquare
    {X B S : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (f : StackInGroupoids.Hom X S) (hf : f = g.vcomp h)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF : RelativeDmCotangentPresentation f)
    (trans : StackCotangentTransitivityForComposite g h hX hB hS
      rel.presentation (hf ▸ pF))
    {W : DerivedCategory (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (i : W ⟶ DerivedCategory.Q.obj rel.resolution)
    (a : W ⟶ (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)
    (δ : rel.presentation.cotangentObject hX hB ⟶ W⟦(1 : ℤ)⟧)
    (hs : Triangle.mk (biprod.lift i a) (biprod.desc rel.morphism
      (-(relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS))) δ ∈ distTriang _) :
    ∃ (A : StableMapAbsoluteObstructionTheory g h f hf hX hB hS rel pF trans)
      (e : W ≅ A.homotopyFiber.fiber),
      e.hom ≫ A.homotopyFiber.inclusion = i ∧ e.hom ≫ A.morphism = a ∧
      IsIso ((DerivedCategory.homologyFunctor _ 0).map a) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map a) := by
  have ht := trans.distinguished
  rw [trans.boundary_eq] at ht
  obtain ⟨out, hd, ho⟩ := exists_fibre_out_of_distinguished_square i a rel.morphism
    (relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS)
    trans.transitivity trans.middle δ ht hs
  let F : HomotopyFiberOfMorphism (rel.morphism ≫ trans.transitivity) := ⟨W, i, out, hd⟩
  have hc : a ≫ relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS =
      i ≫ rel.morphism := by
    have hzero := comp_distTriang_mor_zero₁₂ _ hs
    simp only [Triangle.mk_mor₁, Triangle.mk_mor₂, biprod.lift_desc,
      Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero] at hzero
    exact hzero.symm
  have h₀ := stableMapAbsoluteObstructionTheory_isoH0 g h f hf hX hB hS rel pF trans F a hc ho
  have h₁ := stableMapAbsoluteObstructionTheory_epiHMinus1 g h f hf hX hB hS rel pF trans F a hc ho
  exact ⟨⟨F, a, hc, ho, h₀, h₁⟩, Iso.refl W, Category.id_comp i, Category.id_comp a, h₀, h₁⟩

end HodgeAtoms.Stack
