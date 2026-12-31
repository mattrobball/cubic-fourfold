module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_virtual_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory

set_option synthInstance.maxSize 512

/-- The relative obstruction theory of the stable-map stack over the stack of prestable curves is
isomorphic in the derived category to a complex of two vector bundles of constant ranks in degrees
`-1` and `0`, whose rank difference is the virtual dimension minus `n - 3`. -/
theorem stableMapRelativePOT_exists_ranked_resolution
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B) (q : StackInGroupoids.Hom C B)
    (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) g q
      (TauCeti.Stack.twoFiberProduct.fst g q) (TauCeti.Stack.twoFiberProduct.snd g q)
      (twoFibreProductComm g q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β g q h F)) :
    ∃ (G : CochainComplex (SheafOfModules.{1} (ringCatSheaf
        (structureSheafCommRing (stableMapDMRealization Y n β).X.toSchPseudofunctor))) ℤ)
      (r₁ r₀ : ℕ),
      G.IsStrictlyGE (-1) ∧ G.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree _ (G.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree _ (G.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison _).inv).obj (G.X (-1))) r₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison _).inv).obj (G.X 0)) r₀ ∧
      Nonempty (DerivedCategory.Q.obj D.pot.resolution ≅ DerivedCategory.Q.obj G) ∧
      (Nonempty (GeometricPoint (stableMapDMRealization Y n β).X) →
        (r₀ : ℤ) - r₁ = gwVirtualDimension Y n β - ((n : ℤ) - 3)) := by
  let M := (stableMapDMRealization Y n β).X
  let d : ℕ := TopologicalSpace.dim Y.scheme
  haveI hd : SmoothOfRelativeDimension d Y.structureMap := by
    dsimp only [d]
    infer_instance
  let hYdm : IsDeligneMumford (schemeStack Y.scheme) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y.scheme)
  let hSdm : IsDeligneMumford (schemeStack (Spec (CommRingCat.of ℂ))) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Spec (CommRingCat.of ℂ)))
  obtain ⟨G, r₁, r₀, hG1, hG2, hflf1, hflf0, hr1, hr0, ⟨eG⟩, hdeg⟩ :=
    stableMapVirtualRank Y d n β g q D.hM D.hU hYdm hSdm D.h D.F D.valid.1 D.hc
  let Ω := (sheafDifferentialPair
    (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap) hSdm hYdm).structureMap).1
  have hOSC := (stableMapObstructionComplexWith_iff ..).mp D.valid.2.2.2.2.2
  obtain ⟨-, ⟨eRel⟩, -, _hbc, _hproj, _hPres, eED, _hcomm⟩ := hOSC
  let eRes : DerivedCategory.Q.obj D.pot.resolution ≅ DerivedCategory.Q.obj G :=
    eED ≪≫ eRel ≪≫ eqToIso (relativeMapObstructionComplex_eq D.F
      (TauCeti.Stack.twoFiberProduct.fst g q) hYdm D.hU D.hM Ω) ≪≫ eG
  have hdeg' : Nonempty (GeometricPoint (stableMapDMRealization Y n β).X) →
      (r₀ : ℤ) - (r₁ : ℤ) = gwVirtualDimension Y n β - ((n : ℤ) - 3) := by
    intro hpt
    rw [hdeg hpt, gwVirtualDimension_eq Y d n β]
    ring
  exact ⟨G, r₁, r₀, hG1, hG2, hflf1, hflf0, hr1, hr0, ⟨eRes⟩, hdeg'⟩

end HodgeAtoms.Stack
