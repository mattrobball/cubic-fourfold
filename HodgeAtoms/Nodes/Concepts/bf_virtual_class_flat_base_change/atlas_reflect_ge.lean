module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.relativeCotangentAugmentation_homology_totalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeDmCotangentModulePullback_faithful
public section
open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

/-- A faithful comparison of cohomology objects detects a lower bound. -/
theorem isGE_of_faithfulHomology {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (P : C ⥤ D) (hf : P.Faithful)
    (A : DerivedCategory C) (B : DerivedCategory D) (n : ℤ)
    (e : ∀ i : ℤ, Nonempty ((DerivedCategory.homologyFunctor _ i).obj B ≅
      P.obj ((DerivedCategory.homologyFunctor _ i).obj A)))
    (h : B.IsGE n) : A.IsGE n := by
  refine (DerivedCategory.isGE_iff A n).mpr fun i hi => ?_
  obtain ⟨ei⟩ := e i
  let Y := (DerivedCategory.homologyFunctor _ i).obj A
  have hz : IsZero (P.obj Y) := IsZero.of_iso ((DerivedCategory.isGE_iff B n).mp h i hi) ei.symm
  exact (IsZero.iff_id_eq_zero Y).mpr
    (P.map_injective (hz.eq_of_src (P.map (𝟙 Y)) (P.map (0 : Y ⟶ Y))))

/-- Pullback to a smooth atlas reflects lower cohomology bounds. -/
theorem augmentationReflectsGE {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (a : SmoothAtlas X.toSchPseudofunctor)
    [dX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [dS : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X hX.isAlgebraicStack a))))]
    (A : DerivedCategory (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) (n : ℤ) :
    let S := SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 X.toSchPseudofunctor) a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a n).1.2))
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a hX
    let L := Sheaf.ringedToposTotalLeftPullback _ S ε

    (L.obj A).IsGE n → A.IsGE n := by
  intro S ε L h
  let R := structureSheafCommRing X.toSchPseudofunctor
  exact @isGE_of_faithfulHomology _ _ _ _ _ _ dX dS _
    (relativeDmCotangentModulePullback_faithful hX a) A (L.obj A) n
    (fun i => (@relativeCotangentAugmentation_homologyFunctor_totalLeftPullback _ hX a dX dS i).map (fun e => e.app A)) h

end HodgeAtoms.Stack
