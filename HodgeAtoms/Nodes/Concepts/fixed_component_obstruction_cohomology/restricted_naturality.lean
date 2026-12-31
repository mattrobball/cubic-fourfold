module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Restricting the descent isomorphisms along a pair of action squares preserves
the equivariance of a morphism. -/
theorem fixedObstructionDescentIso_natural
    {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : (p' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (after : (a' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    {E L : DerivedCategory (DifferentialStackModules X)} (φ : E ⟶ L)
    (oE : (dmStackDerivedPullback p hX hTX).obj E ≅ (dmStackDerivedPullback a hX hTX).obj E)
    (oL : (dmStackDerivedPullback p hX hTX).obj L ≅ (dmStackDerivedPullback a hX hTX).obj L)
    (hφ : (dmStackDerivedPullback p hX hTX).map φ ≫ oL.hom =
          oE.hom ≫ (dmStackDerivedPullback a hX hTX).map φ) :
    (dmStackDerivedPullback p' hF hTF).map ((dmStackDerivedPullback i hX hF).map φ) ≫
      (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF L oL).hom =
    (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF E oE).hom ≫
      (dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map φ) := by
  have paste {C : Type _} [Category C] {A B C₁ D A' B' C₁' D' : C}
      {f : A ⟶ B} {g : B ⟶ C₁} {k : C₁ ⟶ D}
      {f' : A' ⟶ B'} {g' : B' ⟶ C₁'} {k' : C₁' ⟶ D'}
      {x : A ⟶ A'} {y : B ⟶ B'} {z : C₁ ⟶ C₁'} {w : D ⟶ D'}
      (hf : x ≫ f' = f ≫ y) (hg : y ≫ g' = g ≫ z) (hk : z ≫ k' = k ≫ w) :
      x ≫ f' ≫ g' ≫ k' = (f ≫ g ≫ k) ≫ w := by
    rw [← Category.assoc, hf, Category.assoc, ← Category.assoc y, hg,
      Category.assoc g, hk, Category.assoc, Category.assoc]
  have mid := congrArg (dmStackDerivedPullback h hTX hTF).map hφ
  rw [Functor.map_comp, Functor.map_comp] at mid
  rw [fixedObstructionDescentIso_def, fixedObstructionDescentIso_def]
  exact paste ((dmDerivedPullbackSquareOfTwoCell i p' p h before hX hF hTX hTF).hom.naturality φ)
    mid ((dmDerivedPullbackSquareOfTwoCell i a' a h after hX hF hTX hTF).inv.naturality φ)

end HodgeAtoms
