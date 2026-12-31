module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.induced_linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.induced_transfer.api

public section
open CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open HodgeAtoms.Stack
universe u

/-- Pull both projection equations back to the same comparison on cohomology. -/
theorem Stack.IsInducedCohomologyLinearization.exists_source_pair
    {P X : StackInGroupoids.{u}}
    {p a : StackInGroupoids.Hom P X} {hX : IsDeligneMumford X} {hP : IsDeligneMumford P}
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    {K L W : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    {α : (dmStackDerivedPullback p hX hP).obj K ⟶ (dmStackDerivedPullback a hX hP).obj K}
    {β : (dmStackDerivedPullback p hX hP).obj L ⟶ (dmStackDerivedPullback a hX hP).obj L}
    {γ : (dmStackDerivedPullback p hX hP).obj W ⟶ (dmStackDerivedPullback a hX hP).obj W}
    {n : ℤ}
    {m : (dmModulePullback p hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj L) ⟶
        (dmModulePullback a hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj L)}
    (hm : IsInducedCohomologyLinearization p a hX hP L β n m)
    {r : (dmModulePullback p hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj W) ⟶
        (dmModulePullback a hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj W)}
    (hr : IsInducedCohomologyLinearization p a hX hP W γ n r)
    (f : K ⟶ L) (g : K ⟶ W)
    (hf : (dmStackDerivedPullback p hX hP).map f ≫ β =
      α ≫ (dmStackDerivedPullback a hX hP).map f)
    (hg : (dmStackDerivedPullback p hX hP).map g ≫ γ =
      α ≫ (dmStackDerivedPullback a hX hP).map g) :
    ∃ l : (dmModulePullback p hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj K) ⟶
        (dmModulePullback a hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj K),
      IsInducedCohomologyLinearization p a hX hP K α n l ∧
      (dmModulePullback p hX hP).map ((DerivedCategory.homologyFunctor _ n).map f) ≫ m =
        l ≫ (dmModulePullback a hX hP).map ((DerivedCategory.homologyFunctor _ n).map f) ∧
      (dmModulePullback p hX hP).map ((DerivedCategory.homologyFunctor _ n).map g) ≫ r =
        l ≫ (dmModulePullback a hX hP).map ((DerivedCategory.homologyFunctor _ n).map g) := by
  obtain ⟨l, hl, hlf⟩ := hm.exists_source f hf
  exact ⟨l, hl, hlf, hl.naturality hr g hg⟩

/-- Cancel against the two target comparisons after pulling back to the double action. -/
theorem actionCocycle_of_jointlyMonic
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {P A : C ⥤ D} {Q M B : D ⥤ E}
    (m : P ⋙ Q ≅ P ⋙ M) (w : A ⋙ Q ≅ P ⋙ B) (z : A ⋙ M ≅ A ⋙ B)
    {X Y Z : C} (x : P.obj X ⟶ A.obj X) (y : P.obj Y ⟶ A.obj Y) (u : P.obj Z ⟶ A.obj Z)
    (f : X ⟶ Y) (g : X ⟶ Z)
    (hf : P.map f ≫ y = x ≫ A.map f) (hg : P.map g ≫ u = x ≫ A.map g)
    (hy : M.map y ≫ z.hom.app Y = m.inv.app Y ≫ Q.map y ≫ w.hom.app Y ≫ B.map y)
    (hu : M.map u ≫ z.hom.app Z = m.inv.app Z ≫ Q.map u ≫ w.hom.app Z ≫ B.map u)
    (hm : ∀ v v' : M.obj (P.obj X) ⟶ B.obj (A.obj X),
      v ≫ B.map (A.map f) = v' ≫ B.map (A.map f) →
      v ≫ B.map (A.map g) = v' ≫ B.map (A.map g) → v = v') :
    M.map x ≫ z.hom.app X = m.inv.app X ≫ Q.map x ≫ w.hom.app X ≫ B.map x := by
  have aux {T : C} (i : X ⟶ T) (t : P.obj T ⟶ A.obj T)
      (hi : P.map i ≫ t = x ≫ A.map i)
      (ht : M.map t ≫ z.hom.app T = m.inv.app T ≫ Q.map t ≫ w.hom.app T ≫ B.map t) :
      (M.map x ≫ z.hom.app X) ≫ B.map (A.map i) =
        (m.inv.app X ≫ Q.map x ≫ w.hom.app X ≫ B.map x) ≫ B.map (A.map i) := by
    have hz : z.hom.app X ≫ B.map (A.map i) = M.map (A.map i) ≫ z.hom.app T :=
      (z.hom.naturality i).symm
    have hw : w.hom.app X ≫ B.map (P.map i) = Q.map (A.map i) ≫ w.hom.app T :=
      (w.hom.naturality i).symm
    have hn : M.map (P.map i) ≫ m.inv.app T = m.inv.app X ≫ Q.map (P.map i) :=
      m.inv.naturality i
    simp only [Category.assoc]
    rw [hz, ← Category.assoc, ← M.map_comp, ← hi, M.map_comp, Category.assoc, ht,
      ← Category.assoc, hn, Category.assoc, ← Category.assoc (Q.map (P.map i)),
      ← Q.map_comp, hi, Q.map_comp, Category.assoc, ← B.map_comp, ← hi, B.map_comp,
      ← Category.assoc (w.hom.app X), hw, Category.assoc]
  exact hm _ _ (aux f y hf hy) (aux g u hg hu)

end HodgeAtoms
