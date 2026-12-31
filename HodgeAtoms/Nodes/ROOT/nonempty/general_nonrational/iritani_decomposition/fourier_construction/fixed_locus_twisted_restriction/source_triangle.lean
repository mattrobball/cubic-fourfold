module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory

public section

open CategoryTheory CategoryTheory.Pretriangulated TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory

/-- The supplied absolute arrow completes the source deformation triangle
with the specified relative morphism and both cotangent squares. -/
theorem bigJFixed_source_triangle
    {X B S : StackInGroupoids.{u}}
    {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
    {f : StackInGroupoids.Hom X S} {hf : f = g.vcomp h}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack S}
    {rel : RelativePerfectObstructionTheory g hX hB}
    {pF : RelativeDmCotangentPresentation f}
    {trans : StackCotangentTransitivityForComposite g h hX hB hS
      rel.presentation (hf ▸ pF)}
    (A : StableMapAbsoluteObstructionTheory g h f hf hX hB hS rel pF trans)
    {W : DerivedCategory (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (j : W ≅ A.homotopyFiber.fiber)
    (a : W ⟶ (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)
    (ha : a = j.hom ≫ A.morphism) :
    let i := j.hom ≫ A.homotopyFiber.inclusion
    let δ := A.homotopyFiber.out ≫ j.inv⟦(1 : ℤ)⟧'
    Triangle.mk i (rel.morphism ≫ trans.transitivity) δ ∈ distTriang _ ∧
    a ≫ relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS =
      i ≫ rel.morphism ∧
    δ ≫ a⟦(1 : ℤ)⟧' = trans.middle := by
  subst a
  intro i δ
  refine ⟨?_, ?_, ?_⟩
  · refine isomorphic_distinguished _ A.homotopyFiber.distinguished _
      (Triangle.isoMk _ _ j (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · exact Category.comp_id _
    · simp
    · simp [δ, ← Functor.map_comp]
  · rw [Category.assoc, A.comm_changeBase, ← Category.assoc]
  · unfold δ
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc, A.comm_out]

end HodgeAtoms
