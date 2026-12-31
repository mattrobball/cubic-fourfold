module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.flat_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.ranked_module_stalk
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padded_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Let `N` be a sheaf of modules of rank `r` on the small étale site of a stack. The stalk of its
derived pullback along any morphism of ringed topoi is a free module of rank `r` in degree `0`. -/
theorem exists_stalk_pullback_degreeZero
    {X : StackInGroupoids.{u}} {D : Type (u + 1)} [SmallCategory.{u + 1} D]
    {Ktop : GrothendieckTopology D}
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify Ktop AddCommGrpCat.{u + 1}] [Ktop.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (S : Sheaf Ktop CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S))]
    (q : Ktop.Point)
    [HasDerivedCategory.{u + 1}
      (ModuleCat.{u + 1} ((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj))]
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (r : ℕ) (hN : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj N) r) :
    ∃ F : CochainComplex
        (ModuleCat.{u + 1} ((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)) ℤ,
      Nonempty (F.X 0 ≅ ModuleCat.of _ (ULift.{u + 1} (Fin r) →
        (q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)) ∧
      (∀ i, i ≠ 0 → IsZero (F.X i)) ∧
      Nonempty ((Stacks.derivedModuleFiber q S).obj
        ((Sheaf.ringedToposTotalLeftPullback _ S φ).obj
          ((DerivedCategory.singleFunctor _ 0).obj N)) ≅ DerivedCategory.Q.obj F) := by
  let G := (CochainComplex.singleFunctor (SheafOfModules.{u + 1}
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) 0).obj N
  let e0 : G.X 0 ≅ N := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N
  have hz : ∀ i, i ≠ 0 → IsZero (G.X i) := fun i hi =>
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N i hi
  have hflat : ∀ i, _root_.Flat.{u + 1} (structureSheafCommRing X.toSchPseudofunctor) (G.X i) := by
    intro i
    by_cases h : i = 0
    · subst h
      exact Sheaf.isFiniteLocallyFree_flat.{u + 1} _ _
        ((SheafOfModules.isFiniteLocallyFree.{u + 1, u + 1, u + 1}
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso e0.symm
          (isFiniteLocallyFree_of_etaleModuleHasRank N r hN))
    · exact Sheaf.isZero_flat.{u + 1} _ _ (hz i h)
  have hLE : G.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hz i (by omega)
  obtain ⟨F, hFX, ⟨hF⟩⟩ := exists_stalk_totalLeftPullback_of_flat _ S φ q G 0 hLE hflat
  obtain ⟨g₀⟩ := stalk_modulePullback_free_of_etaleModuleHasRank S φ q N r hN
  obtain ⟨e₀⟩ := hFX 0
  let Ψ := Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor) S φ ⋙
    Stacks.sheafModuleFiberOfCommRing q S
  refine ⟨F, ⟨e₀ ≪≫ Ψ.mapIso e0 ≪≫ g₀⟩, fun i h => ?_, ⟨?_⟩⟩
  · obtain ⟨e⟩ := hFX i
    have hAdd : (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor) S φ).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
    exact (Ψ.map_isZero (hz i h)).of_iso e
  · exact (Stacks.derivedModuleFiber q S).mapIso
      ((Sheaf.ringedToposTotalLeftPullback _ S φ).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N)) ≪≫ hF

end HodgeAtoms.Stack
