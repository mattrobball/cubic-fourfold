module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The degree-zero representative is compatible with the canonical
pullback composition isomorphism. -/
theorem traceKernel_zero_map_representation {Y U P T : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hT : IsDeligneMumford T)
    (F : StackInGroupoids.Hom U Y) (r : StackInGroupoids.Hom P U)
    (t : StackInGroupoids.Hom P T)
    (Ω : Modules Y) (J : Modules T)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Ω) :
    let f := r.vcomp F
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj (dmModulePullbackObj hY hU F Ω)
    let D := (DerivedCategory.singleFunctor (Modules Y) 0).obj Ω
    let B := (DerivedCategory.singleFunctor (Modules T) 0).obj J
    let d := (dmDerivedPullbackCompIso F r hY hU hP).hom.app D ≫
      (dmStackDerivedPullback r hU hP).map (ringedToposSinglePullbackComparison
        (inducedEtaleRingedToposMorphism F hY hU) 0 Ω)
    ∀ (β : (dmStackDerivedPullback r hU hP).obj A ⟶ (dmStackDerivedPullback t hT hP).obj B),
    ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism f hY hP) 0 Ω ≫
      (DerivedCategory.singleFunctor (Modules P) 0).map
        (dmTraceKernel_zero_map hY hU hP hT F r t Ω J hΩ β).exists.choose =
      (d ≫ β) ≫ ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t hT hP) 0 J := by
  dsimp only
  intro β
  have hd := (dmTraceKernel_zero_map hY hU hP hT F r t Ω J hΩ β).exists.choose_spec
  have hc := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2
    hY hU hP F r
  refine hd.trans ?_
  rw [hc]
  exact (Category.assoc _ β _).symm

end HodgeAtoms.Stack
