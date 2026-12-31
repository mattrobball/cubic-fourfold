module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

/-- Pullback to a test scheme detects the same vanishing through the ordinary étale pullback
as through the Cartesian pullback and étale restriction. -/
theorem etalePoint_map_zero_iff
    {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (M N : StackFiniteLocallyFreeModule Y.X) (δ : M.carrier ⟶ N.carrier)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    let g := projectiveBundlePoint x
    let toY := SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom
    let toT := SheafOfModules.restrictScalars (structureSheafComparison (schemeStack x.base)).hom
    let L := Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hY (schemeStack_isDeligneMumford x.base))
    L.map (toY.map (stackFiniteLocallyFree_toEtaleMap δ)) = 0 ↔
      toT.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap g δ)) = 0 := by
  dsimp only
  let g := projectiveBundlePoint x
  let hT := schemeStack_isDeligneMumford x.base
  let c₀ := stackFiniteLocallyFree_etalePullbackComparison g hY hT M
  let c₁ := stackFiniteLocallyFree_etalePullbackComparison g hY hT N
  haveI : IsIso c₀ := stackFiniteLocallyFree_etalePullbackComparison_point_isIso Y hY M x
  haveI : IsIso c₁ := stackFiniteLocallyFree_etalePullbackComparison_point_isIso Y hY N x
  have hnat := stackFiniteLocallyFree_etalePullbackComparison_naturality g hY hT δ
  change _ ≫ c₁ = c₀ ≫ _ at hnat
  constructor
  · intro h
    apply (cancel_epi c₀).1
    rw [← hnat, h, zero_comp, comp_zero]
  · intro h
    apply (cancel_mono c₁).1
    rw [hnat, h, comp_zero, zero_comp]

end HodgeAtoms.Stack
