module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Regular
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.coaction_fork

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti (ComoduleCat)
open TauCeti.Comodule
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The value of a functorial equalizer on the regular comodule identifies with the object whose comparison to the first term becomes comultiplication in each trivialization, provided both arrows locally correspond to the two iterated comultiplications and the restrictions preserve equalizers and jointly reflect isomorphisms. -/
theorem comoduleDescentRegular
    {K H : Type} [Field K] [AddCommGroup H] [Module K H] [Coalgebra K H]
    {C : Type*} [Category C] [HasEqualizers C] {J : Type*} {E : J → Type*}
    [∀ j, Category (E j)] (P : ∀ j, C ⥤ E j)
    [∀ j, PreservesLimitsOfShape WalkingParallelPair (P j)]
    (hp : JointlyReflectIsomorphisms P)
    {A B : ComoduleCat.{0,0,0} K H ⥤ C} (f g : A ⟶ B) (X : C)
    (G : ∀ j, ModuleCat.{0} K ⥤ E j) :
    let V := ComoduleCat.regular K H
    let Δ := Coalgebra.comul (R := K) (A := H)
    ∀ (i : X ⟶ A.obj V)
      (b : ∀ j, (G j).obj (ModuleCat.of K H) ≅ (P j).obj X)
      (e : ∀ j, (G j).obj (ModuleCat.of K (H ⊗[K] H)) ≅ (P j).obj (A.obj V))
      (d : ∀ j, (G j).obj (ModuleCat.of K ((H ⊗[K] H) ⊗[K] H)) ≅ (P j).obj (B.obj V)),
      (∀ j, (b j).hom ≫ (P j).map i = (G j).map (ModuleCat.ofHom Δ) ≫ (e j).hom) →
      (∀ j, (e j).hom ≫ (P j).map (f.app V) =
        (G j).map (ModuleCat.ofHom (Δ.rTensor H)) ≫ (d j).hom) →
      (∀ j, (e j).hom ≫ (P j).map (g.app V) =
        (G j).map (ModuleCat.ofHom ((TensorProduct.assoc K H H H).symm.toLinearMap ∘ₗ
          Δ.lTensor H)) ≫ (d j).hom) →
      Nonempty ((equalizer f g).obj V ≅ X) := by
  intro V Δ i b e d hi hf hg
  obtain ⟨s⟩ := comoduleCoactionSplitEqualizer (K := K) (H := H) (V := ComoduleCat.regular K H)
  have w : i ≫ f.app V = i ≫ g.app V := by
    apply hp.jointlyFaithful.map_injective
    intro j
    apply (cancel_epi (b j).hom).mp
    rw [(P j).map_comp, (P j).map_comp, ← Category.assoc, ← Category.assoc, hi,
      Category.assoc, Category.assoc, hf, hg, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun l => l ≫ (d j).hom) (s.map (G j)).condition
  have hl : Nonempty (IsLimit (Fork.ofι i w)) := by
    refine ⟨hp.jointlyReflectsLimit ?_⟩
    intro j
    refine (isLimitMapConeForkEquiv (P j) w).symm ?_
    exact Fork.isLimitOfIsos _ (s.map (G j)).isEqualizer _ (e j) (d j) (b j)
      (hf j) (hg j) (hi j)
  obtain ⟨hl⟩ := hl
  let ev := (evaluation (ComoduleCat.{0,0,0} K H) C).obj V
  let h := isLimitForkMapOfIsLimit ev (equalizer.condition f g) (equalizerIsEqualizer f g)
  exact ⟨h.conePointUniqueUpToIso hl⟩

end HodgeAtoms
