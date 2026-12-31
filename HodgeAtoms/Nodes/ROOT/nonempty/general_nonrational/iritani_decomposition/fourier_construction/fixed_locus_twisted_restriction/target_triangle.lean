module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation

import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Transport evaluation transitivity to the target atlas and the absolute
structure morphism used by the marked obstruction theory. -/
theorem bigJFixed_target_triangle
    {X Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack (schemeStack S))
    (g : St X ⟶ St Y) (h : St Y ⟶ St (schemeStack S))
    (f f' : St X ⟶ St (schemeStack S))
    (e : g ≫ h ≅ f ≫ 𝟙 _) (e' : g ≫ h ≅ f' ≫ 𝟙 _)
    (A K : RelativeDmCotangentPresentation h) (H : RelativeDmCotangentPresentation f)
    (H' : RelativeDmCotangentPresentation f')
    {U V : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))}
    (ι : U ≅ (dmStackDerivedPullback g hY hX).obj (K.cotangentObject hY hS))
    (m : H.cotangentObject hX hS ⟶ V)
    (δ : V ⟶ ((dmStackDerivedPullback g hY hX).obj (A.cotangentObject hY hS))⟦(1 : ℤ)⟧)
    (tri : Triangle.mk (RelativeDmCotangentDescent hY hX hS hS h f g (𝟙 _) e A H).val
      m δ ∈ distTriang _) :
    ∃ m' δ', Triangle.mk (ι.hom ≫
      (RelativeDmCotangentDescent hY hX hS hS h f' g (𝟙 _) e' K H').val)
      (m' : H'.cotangentObject hX hS ⟶ V) δ' ∈ distTriang _ := by
  have hf : f = f' := hom_schemeStack_eq_of_iso (X := X) (S := S)
    ((Bicategory.rightUnitor f).symm ≪≫ e.symm ≪≫ e' ≪≫ Bicategory.rightUnitor f')
  subst f'
  have he : e = e' := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro b
    apply Cat.Hom₂.ext
    ext x
    exact Discrete.hom_eq (X := _) (Y := _)
  subst e'
  let i := ι ≪≫ (dmStackDerivedPullback g hY hX).mapIso (dmCotangentIdentitySquareIso hY hS h K A)
  let j := dmCotangentIdentitySquareIso hX hS f H H'
  have left := dmStackDerivedPullback_map_identitySquareIso_comp hY hX hS hS h f g (𝟙 _) e K A H
  have right := relativeDmCotangentDescent_comp_identitySquareIso hY hX hS hS h f g (𝟙 _) e K H H'
  refine ⟨j.inv ≫ m, δ ≫ i.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _ tri _
    (Triangle.isoMk _ _ i j.symm (Iso.refl _) ?_ ?_ ?_)⟩
  · dsimp only [Triangle.mk_mor₁, Iso.symm_hom, i, Iso.trans_hom, Functor.mapIso_hom, j]
    rw [Category.assoc, Category.assoc, left, ← right, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  · simp
  · simp

end HodgeAtoms
