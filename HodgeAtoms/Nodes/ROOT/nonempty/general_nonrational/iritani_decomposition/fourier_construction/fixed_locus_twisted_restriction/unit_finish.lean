module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_transport
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
/-- Compare lifted paths after identifying the last cotangent object and both unit maps. -/
theorem bigJFixed_unit_finish {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {K M : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))} {N L L' : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))}
    (a : (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).obj K ⟶ M)
    (b : (dmStackDerivedPullback g hX hY).obj M ⟶ L)
    (c : (dmStackDerivedPullback g hX hY).obj K ⟶ N)
    (d : (dmStackDerivedPullback (𝟙 Y.toSchPseudofunctor) hY hY).obj N ⟶ L')
    (a₀ : K ⟶ M) (c₀ : (dmStackDerivedPullback g hX hY).obj K ⟶ N)
    (d₀ : N ⟶ L') (d₁ : N ⟶ L) (hL : L' = L) (hd : HEq d₀ d₁)
    (ha : a₀ = (dmDerivedPullbackIdentityIso X hX).inv.app K ≫ a)
    (hc : c₀ = c)
    (he : d₀ = (dmDerivedPullbackIdentityIso Y hY).inv.app N ≫ d)
    (hp : HEq ((dmDerivedPullbackCompIso (𝟙 X.toSchPseudofunctor) g hX hX hY).hom.app K ≫
      (dmStackDerivedPullback g hX hY).map a ≫ b)
      ((dmDerivedPullbackCompIso g (𝟙 Y.toSchPseudofunctor) hX hY hY).hom.app K ≫
        (dmStackDerivedPullback (𝟙 Y.toSchPseudofunctor) hY hY).map c ≫ d)) :
    c₀ ≫ d₁ = (dmStackDerivedPullback g hX hY).map a₀ ≫ b := by
  subst L'
  rw [hc, ← eq_of_heq hd, he, ha]
  exact bigJFixed_unit_transport hX hY g a b c d hp

end HodgeAtoms.Stack
