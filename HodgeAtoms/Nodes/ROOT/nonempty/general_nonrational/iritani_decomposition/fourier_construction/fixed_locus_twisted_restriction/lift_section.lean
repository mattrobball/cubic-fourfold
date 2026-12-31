module
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.homology_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Degree zero homology is bijective on maps between objects placed in degree zero. -/
theorem bigJFixed_singleH0 {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (U V : C) :
    let L := DerivedCategory.singleFunctor C 0
    let H := DerivedCategory.homologyFunctor C 0
    Function.Bijective (fun f : L.obj U ⟶ L.obj V => H.map f) := by
  intro L H
  let ε : L ⋙ H ≅ 𝟭 C := DerivedCategory.singleFunctorCompHomologyFunctorIso C 0
  have : (L ⋙ H).IsEquivalence := Functor.isEquivalence_of_iso ε.symm
  constructor
  · intro f g h
    obtain ⟨f,rfl⟩ := L.map_surjective f
    obtain ⟨g,rfl⟩ := L.map_surjective g
    exact congrArg L.map ((L ⋙ H).map_injective h)
  · intro f
    exact ⟨L.map ((L ⋙ H).preimage f), (L ⋙ H).map_preimage f⟩

/-- A section on homology lifts to a section between objects concentrated in degree zero, with the prescribed homology map. -/
theorem bigJFixed_liftSection {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {U V A B : C} {Z : DerivedCategory C}
    (e : Z ≅ (DerivedCategory.singleFunctor C 0).obj U)
    (p : Z ⟶ (DerivedCategory.singleFunctor C 0).obj V) :
    let L := DerivedCategory.singleFunctor C 0
    let H := DerivedCategory.homologyFunctor C 0
    ∀ (w : H.obj Z ≅ A) (z : H.obj (L.obj V) ≅ B) (d : A ⟶ B) (s : B ⟶ A),
      H.map p ≫ z.hom = w.hom ≫ d → s ≫ d = 𝟙 _ →
      ∃ l : L.obj V ⟶ Z, l ≫ p = 𝟙 _ ∧ H.map l ≫ w.hom = z.hom ≫ s := by
  intro L H w z d s hp hs
  obtain ⟨f,hf⟩ := (bigJFixed_singleH0 V U).2 (z.hom ≫ s ≫ w.inv ≫ H.map e.hom)
  change H.map f = _ at hf
  let l := f ≫ e.inv
  have hl : H.map l ≫ w.hom = z.hom ≫ s := by
    have he : H.map e.hom ≫ H.map e.inv = 𝟙 _ := by rw [← H.map_comp, e.hom_inv_id, H.map_id]
    unfold l
    rw [H.map_comp, hf, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc w.inv, ← Category.assoc (H.map e.hom), he, Category.id_comp, w.inv_hom_id, Category.comp_id]
  refine ⟨l, (bigJFixed_singleH0 V V).1 ?_, hl⟩
  change H.map (l ≫ p) = H.map (𝟙 _)
  rw [H.map_id, H.map_comp, ← cancel_mono z.hom, Category.assoc, hp, ← Category.assoc,
    hl, Category.assoc, hs, Category.comp_id, Category.id_comp]

/-- The derived restriction of a vector bundle placed in degree zero is isomorphic to its ordinary restriction in degree zero. -/
theorem bigJFixed_pullSingle {X F : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (M : DifferentialStackModules X)
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M) :
    Nonempty ((dmStackDerivedPullback i hX hF).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((dmModulePullback i hX hF).obj M)) := by
  have := singlePullbackIsIsoOfFiniteLocallyFree _ _ (inducedEtaleRingedToposMorphism i hX hF) M hM
  unfold dmModulePullback
  exact ⟨asIso (ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism i hX hF) 0 M)⟩

end HodgeAtoms
