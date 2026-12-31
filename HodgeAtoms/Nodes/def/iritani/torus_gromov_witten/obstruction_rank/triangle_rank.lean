module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.homotopy_fiber_of_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
public import Mathlib.Analysis.Complex.Basic
import StacksFrontier.Homology.DerivedCategory.LocallySmall
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_sum
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.cotangent_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.augmentation_pullback
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.flat_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.ranked_module_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory

/-- Let `B` be smooth of dimension `d` over `ℂ`, `g : X ⟶ B` a map from a Deligne-Mumford stack with
a geometric point, and `A` the homotopy fibre of a map from a complex `G` to the shifted pullback of
the cotangent complex of `B`. If `A` and `G` are complexes of two vector bundles of ranks `r₁, r₀`
and `s₁, s₀` in degrees `-1, 0`, then `r₀ - r₁ = (s₀ - s₁) + d`. -/
theorem rank_sub_eq_of_homotopyFiber
    {X : StackInGroupoids.{0}} {B : StackOver (Spec (CommRingCat.of ℂ))} {d : ℤ}
    (hsm : SmoothAlgebraicStackOfDimension B d)
    (g : StackInGroupoids.Hom X B.X)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (pG : RelativeDmCotangentPresentation g)
    (pF : RelativeDmCotangentPresentation (g.vcomp B.toBase))
    (trans : StackCotangentTransitivityForComposite g B.toBase hX hB hS pG pF)
    (x : GeometricPoint X)
    (E G : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ℤ)
    (φ : DerivedCategory.Q.obj G ⟶ trans.pullback⟦(1 : ℤ)⟧) (A : HomotopyFiberOfMorphism φ)
    (e : Nonempty (DerivedCategory.Q.obj E ≅ A.fiber)) (r₁ r₀ s₁ s₀ : ℕ)
    (hE : E.IsStrictlyGE (-1) ∧ E.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree _ (E.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree _ (E.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv).obj (E.X (-1))) r₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv).obj (E.X 0)) r₀)
    (hG : G.IsStrictlyGE (-1) ∧ G.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree _ (G.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree _ (G.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv).obj (G.X (-1))) s₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv).obj (G.X 0)) s₀) :
    (r₀ : ℤ) - r₁ = ((s₀ : ℤ) - s₁) + d := by
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) pG.source hX
  obtain ⟨q, hnt, hq⟩ := exists_point_stalk_smoothRelativeCotangentOnCech hsm g hX hB hS pG pF.base
    trans.chartComparison.baseMap trans.chartComparison.baseComm trans.atlasLift x
  let S := SimplicialSpaceEtaleSite.structureSheaf
    (representedSmoothCech X hX.isAlgebraicStack pG.source)
  let _ : HasDerivedCategory.{1} (ModuleCat.{1} ((q.presheafFiber (A := CommRingCat.{1})).obj
    S.obj)) := Stacks.ModuleCat.hasDerivedCategory
  obtain ⟨t₀, t₁, H, ht, h0, h1, hz, ⟨eH⟩⟩ := hq
  obtain ⟨eP⟩ := smoothRelativeCotangentPullbackToDm_augmentation_pullback_iso g B.toBase hX hB hS
    hsm.2.1 pG pF.base trans.chartComparison.baseMap trans.chartComparison.baseComm trans.atlasLift
  obtain ⟨E', a1, a0, az, ⟨eE⟩⟩ := exists_stalk_pullback_of_ranks S ε q E hE.1 hE.2.1 hE.2.2.1
    hE.2.2.2.1 r₁ r₀ hE.2.2.2.2.1 hE.2.2.2.2.2
  obtain ⟨G', b1, b0, bz, ⟨eG⟩⟩ := exists_stalk_pullback_of_ranks S ε q G hG.1 hG.2.1 hG.2.2.1
    hG.2.2.2.1 s₁ s₀ hG.2.2.2.2.1 hG.2.2.2.2.2
  let L := Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing X.toSchPseudofunctor) S ε
  obtain ⟨⟨hComm, hTri⟩, -, -⟩ := Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing X.toSchPseudofunctor) S ε
  let _ : L.CommShift ℤ := hComm
  have : L.IsTriangulated := hTri
  let Φ := L ⋙ Stacks.derivedModuleFiber q S
  obtain ⟨e⟩ := e
  rw [← ht]
  refine rank_sub_eq_of_distTriang _ (Φ.map_distinguished _ A.distinguished) E' G' H r₁ r₀ s₁ s₀ t₀
    t₁ a1 a0 az b1 b0 bz h0 h1 hz ⟨Φ.mapIso e.symm ≪≫ eE⟩ ⟨eG⟩ ⟨?_⟩
  exact (Φ.commShiftIso (1 : ℤ)).app trans.pullback ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
    (Φ.mapIso (eqToIso trans.pullback_eq) ≪≫ (Stacks.derivedModuleFiber q S).mapIso eP ≪≫ eH)

end HodgeAtoms.Stack
