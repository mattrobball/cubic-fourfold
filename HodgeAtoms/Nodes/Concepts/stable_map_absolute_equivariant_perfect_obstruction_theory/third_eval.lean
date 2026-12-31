module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.QuasiIso
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits

public section
open CategoryTheory AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

/-- A sectionwise quasi-isomorphism on the alternating complexes remains
a quasi-isomorphism after sheafification and reindexing. -/
@[blueprint "HodgeAtoms.Stack.towerCochainFunctor_quasiIso_of_eval"]
theorem towerCochainFunctor_quasiIso_of_eval {E : Type u} [SmallCategory E]
    {J : GrothendieckTopology E} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    {X Y : SimplicialObject (PresheafOfModulesOfCommRing.{u} R.obj)}
    (g : X ⟶ Y)
    (h : ∀ U : Eᵒᵖ, QuasiIso ((alternatingFaceMapComplex _).map
      (Functor.whiskerRight g (PresheafOfModules.evaluation.{u} (ringCatSheaf R).obj U)))) :
    QuasiIso ((towerCochainFunctor R).map g) := by
  let F := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  have hq : QuasiIso ((alternatingFaceMapComplex _).map g) := by
    apply Stacks.PresheafOfModules.quasiIso_of_forall_quasiIso_evaluation
    intro U
    let G := PresheafOfModules.evaluation.{u} (ringCatSheaf R).obj U
    change QuasiIso (((alternatingFaceMapComplex _) ⋙
      G.mapHomologicalComplex (ComplexShape.down ℕ)).map g)
    rw [map_alternatingFaceMapComplex G]
    exact h U
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  have : F.PreservesHomology := Functor.preservesHomologyOfExact _
  refine (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingDownNat).mpr ?_
  change QuasiIso ((((SimplicialObject.whiskering _ _).obj F) ⋙
    alternatingFaceMapComplex _).map g)
  rw [← map_alternatingFaceMapComplex F]
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    ((alternatingFaceMapComplex _).map g) F

end HodgeAtoms.Stack
