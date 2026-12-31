module
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoverDenseSheafifyLocal

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- Line comparisons on a cover-dense collection of tests descend when
they commute with every arrow between those tests, including deck arrows. -/
theorem bigJFixed_cap_dense {X : StackInGroupoids.{0}}
    {I : Type 1} (p : I → X.toSchPseudofunctor.CoGrothendieck)
    [h : (inducedFunctor p).IsCoverDense
      ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)]
    (A B : StackFiniteLocallyFreeModule X)
    (e : ∀ i, A.carrier.val.obj (op (p i)) ≅ B.carrier.val.obj (op (p i)))
    (nat : ∀ i j (u : p i ⟶ p j) (z : A.carrier.val.obj (op (p j))),
      (e i).hom (A.carrier.val.map u.op z) = B.carrier.val.map u.op ((e j).hom z)) :
    Nonempty (A.carrier ≅ B.carrier) := by
  let K := (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology
  let T := inducedFunctor p
  let a : (PresheafOfModules.pushforward₀ T _).obj A.carrier.val ⟶ (PresheafOfModules.pushforward₀ T _).obj B.carrier.val :=
    { app := fun i => (e i.unop).hom
      naturality := fun {x y} f => ModuleCat.hom_ext
        (LinearMap.ext fun z => nat _ _ f.unop.hom z) }
  let b : (PresheafOfModules.pushforward₀ T _).obj B.carrier.val ⟶ (PresheafOfModules.pushforward₀ T _).obj A.carrier.val :=
    { app := fun i => (e i.unop).inv
      naturality := by
        intro x y f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        apply (ConcreteCategory.bijective_of_isIso (e y.unop).hom).1
        change (e y.unop).hom ((e y.unop).inv (B.carrier.val.map f.unop.hom.op z)) =
          (e y.unop).hom (A.carrier.val.map f.unop.hom.op ((e x.unop).inv z))
        rw [nat]
        exact (ConcreteCategory.congr_hom (e y.unop).inv_hom_id _).trans
          (congrArg (fun w => B.carrier.val.map f.unop.hom.op w)
            (ConcreteCategory.congr_hom (e x.unop).inv_hom_id z).symm) }
  have bij (L M : StackFiniteLocallyFreeModule X) :=
    Stacks.PresheafOfModules.bijective_pushforward₀_map (K := K)
      (G := T) (M := L.carrier.val) M.carrier.isSheaf
  obtain ⟨u, hu⟩ := (bij A B).2 a
  obtain ⟨v, hv⟩ := (bij B A).2 b
  dsimp only at hu hv
  refine ⟨⟨⟨u⟩, ⟨v⟩, SheafOfModules.hom_ext ?_, SheafOfModules.hom_ext ?_⟩⟩
  · apply (bij A A).1
    change (PresheafOfModules.pushforward₀ T _).map (u ≫ v) = (PresheafOfModules.pushforward₀ T _).map (𝟙 _)
    erw [Functor.map_comp, hu, hv]
    exact PresheafOfModules.hom_ext fun x => (e x.unop).hom_inv_id
  · apply (bij B B).1
    change (PresheafOfModules.pushforward₀ T _).map (v ≫ u) = (PresheafOfModules.pushforward₀ T _).map (𝟙 _)
    erw [Functor.map_comp, hv, hu]
    exact PresheafOfModules.hom_ext fun x => (e x.unop).inv_hom_id
end HodgeAtoms
