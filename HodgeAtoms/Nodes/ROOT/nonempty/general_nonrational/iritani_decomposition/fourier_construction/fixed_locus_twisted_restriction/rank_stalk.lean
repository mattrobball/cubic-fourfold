module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.ranked_module_stalk
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.homology_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.local_rank

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Expected rank is detected at any nontrivial stalk after derived pullback. -/
theorem bigJFixed_rank_stalk
    {X : StackInGroupoids.{0}} {D : Type 1} [SmallCategory.{1} D]
    {Ktop : GrothendieckTopology D}
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasSheafify Ktop AddCommGrpCat.{1}] [Ktop.WEqualsLocallyBijective AddCommGrpCat.{1}]
    (S : Sheaf Ktop CommRingCat.{1})
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) S)
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf S))]
    (q : Ktop.Point)
    [HasDerivedCategory.{1}
      (ModuleCat.{1} ((q.presheafFiber (A := CommRingCat.{1})).obj S.obj))]
    (G : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ℤ)
    (hGE : G.IsStrictlyGE (-1)) (hLE : G.IsStrictlyLE 0)
    (f₁ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (G.X (-1)))
    (f₀ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (G.X 0)) (r₁ r₀ : ℕ)
    (h₁ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv).obj (G.X (-1))) r₁)
    (h₀ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv).obj (G.X 0)) r₀)
    (n : ℕ) (hn : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv).obj
        ((DerivedCategory.homologyFunctor _ 0).obj (DerivedCategory.Q.obj G))) n)
    [Nontrivial ((q.presheafFiber (A := CommRingCat.{1})).obj S.obj)] :
    (r₀ : ℤ) - r₁ = n ↔ IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      ((Stacks.derivedModuleFiber q S).obj
        ((Sheaf.ringedToposTotalLeftPullback _ S φ).obj (DerivedCategory.Q.obj G)))) := by
  obtain ⟨F, ha, hb, hz, ⟨e⟩⟩ := exists_stalk_pullback_of_ranks S φ q G hGE hLE f₁ f₀ r₁ r₀ h₁ h₀
  obtain ⟨u⟩ := stalk_modulePullback_free_of_etaleModuleHasRank S φ q _ n hn
  let T := Stacks.sheafModuleFiberOfCommRing q S
  obtain ⟨v, -⟩ := homology_mapDerivedCategory T 0
  have : (DerivedCategory.Q.obj G).IsLE 0 :=
    (DerivedCategory.isLE_Q_obj_iff G 0).mpr (by infer_instance)
  let g := Sheaf.ringedToposTotalLeftPullback_homologyIso _ S φ 0 (DerivedCategory.Q.obj G)
  let c (i : ℤ) := (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app F
  rw [bigJFixed_local_rank F ha hb hz (n := n)
    ⟨(c 0).symm ≪≫ v.app _ ≪≫ T.mapIso g ≪≫ u⟩]
  exact ⟨fun h => h.of_iso (c (-1)), fun h => h.of_iso (c (-1)).symm⟩

end HodgeAtoms
