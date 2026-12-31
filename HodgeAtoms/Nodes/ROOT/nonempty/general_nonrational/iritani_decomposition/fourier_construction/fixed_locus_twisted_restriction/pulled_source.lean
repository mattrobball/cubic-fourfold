module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree

public section

open CategoryTheory CategoryTheory.Pretriangulated TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory

/-- Derived pullback preserves the source triangle and its two cotangent comparisons. -/
theorem bigJFixed_pulled_source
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
    (ha : a = j.hom ≫ A.morphism)
    {Q : StackInGroupoids.{u}} (hQ : IsDeligneMumford Q) (τ : StackInGroupoids.Hom Q X) :
    let i := j.hom ≫ A.homotopyFiber.inclusion
    let δ := A.homotopyFiber.out ≫ j.inv⟦(1 : ℤ)⟧'
    let F := dmStackDerivedPullback τ hX hQ
    ∃ c : F.obj (trans.pullback⟦(1 : ℤ)⟧) ⟶ (F.obj W)⟦(1 : ℤ)⟧,
      Triangle.mk (F.map i) (F.map rel.morphism ≫ F.map trans.transitivity) c ∈ distTriang _ ∧
      F.map a ≫ F.map (relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS) =
        F.map i ≫ F.map rel.morphism ∧
      ∃ e : F.obj ((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject
          hX hS⟦(1 : ℤ)⟧) ≅
          (F.obj ((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject
            hX hS))⟦(1 : ℤ)⟧,
        c ≫ (F.map a)⟦(1 : ℤ)⟧' = F.map trans.middle ≫ e.hom := by
  intro i δ F
  obtain ⟨ht, hb, hm⟩ := bigJFixed_source_triangle A j a ha
  obtain ⟨hs, htri⟩ := (dmStackDerivedPullback_isTriangulated_isLE τ hX hQ).1
  letI : F.CommShift ℤ := hs
  letI : F.IsTriangulated := htri
  refine ⟨F.map δ ≫ (F.commShiftIso (1 : ℤ)).hom.app W, ?_, ?_,
    (F.commShiftIso (1 : ℤ)).app _, ?_⟩
  · rw [← F.map_comp]
    exact F.map_distinguished _ ht
  · rw [← F.map_comp, ← F.map_comp, hb]
  · rw [Category.assoc, ← F.commShiftIso_hom_naturality, ← Category.assoc, ← F.map_comp]
    exact congrArg (fun m => F.map m ≫ _) hm

end HodgeAtoms
