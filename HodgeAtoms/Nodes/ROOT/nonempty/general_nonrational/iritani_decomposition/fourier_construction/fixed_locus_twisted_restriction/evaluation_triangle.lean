module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation

public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Pretriangulated TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Transport evaluation transitivity to the absolute cotangent presentation
specified by the stable map theory, retaining the evaluation differential. -/
theorem bigJFixed_evaluation_triangle
    {X Y S : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack S)
    (g : St X ⟶ St Y) (h : St Y ⟶ St S)
    (P : RelativeDmCotangentPresentation g)
    (L H : RelativeDmCotangentPresentation (g.vcomp h))
    (t : StackCotangentTransitivityForComposite g h hX hY.isAlgebraicStack hS P L)
    (K : RelativeDmCotangentPresentation h)
    (e : g ≫ h ≅ g.vcomp h ≫ 𝟙 _)
    {A : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))}
    (ι : A ⟶ (dmStackDerivedPullback g hY hX).obj (K.cotangentObject hY hS))
    (i : A ≅ t.pullback)
    (first : i.hom ≫ t.first = ι ≫
      (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e K L).val) :
    Triangle.mk
      (ι ≫ (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e K H).val)
      ((dmCotangentIdentitySquareIso hX hS (g.vcomp h) L H).inv ≫
        relativeDmCotangentChangeBaseMap h _ t.chartComparison hX hY.isAlgebraicStack hS)
      (t.transitivity ≫ i.inv⟦(1 : ℤ)⟧') ∈ distTriang _ := by
  let q := relativeDmCotangentChangeBaseMap h _ t.chartComparison hX hY.isAlgebraicStack hS
  have lower : Triangle.mk t.first q t.transitivity ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    apply (rotate_distinguished_triangle _).mpr
    have ht := t.distinguished
    rw [t.middle_eq, t.boundary_eq] at ht
    exact ht
  let j := dmCotangentIdentitySquareIso hX hS (g.vcomp h) L H
  have ch := relativeDmCotangentDescent_comp_identitySquareIso hY hX hS hS
    h (g.vcomp h) g (𝟙 _) e K L H
  refine isomorphic_distinguished _ lower _
    (Triangle.isoMk _ _ i j.symm (Iso.refl _) ?_ ?_ ?_)
  · dsimp only [Triangle.mk_mor₁, Iso.symm_hom, j]
    rw [first, ← ch, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp [q,j]
  · simp

end HodgeAtoms
