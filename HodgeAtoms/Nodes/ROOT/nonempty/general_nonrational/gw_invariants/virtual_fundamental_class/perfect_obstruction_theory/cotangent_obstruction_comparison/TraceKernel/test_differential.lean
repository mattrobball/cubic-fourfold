module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_map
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

/-- The ordinary differential associated to a degree-zero test class. -/
def dmTraceKernel_test_differential
    {U Y M T : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (g : StackInGroupoids.Hom T M)
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (Ω : Modules Y) (J : Modules T) (K : Der M)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Ω)
    (s : (DerivedCategory.singleFunctor (Modules U) 0).obj (dmModulePullbackObj hY hU F Ω) ⟶
      (dmStackDerivedPullback π hM hU).obj K)
    (x : dmExtGroup hM hT g K J 0) :
    let P := twoFibreProductStack π g
    let hP := dmStackFibreProduct_isDeligneMumford π g hU hM hT
    let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g
    let t : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd π g
    dmModulePullbackObj hY hP (r.vcomp F) Ω ⟶ dmModulePullbackObj hT hP t J := by
  intro P hP r t
  let e := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hT hP g t).symm ≪≫
    (dmEtaleDerivedTwoMorphism hM hP (twoFibreProductComm π g)).symm ≪≫
    dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hU hP π r
  let β := ((dmStackDerivedPullback r hU hP).map s ≫ e.inv.app K) ≫
    (dmStackDerivedPullback t hT hP).map x
  exact (dmTraceKernel_zero_map hY hU hP hT F r t Ω J hΩ β).exists.choose

/-- Characterization of the test differential by its pullback to single complexes. -/
theorem dmTraceKernel_test_differential_spec
    {U Y M T : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (g : StackInGroupoids.Hom T M)
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (Ω : Modules Y) (J : Modules T) (K : Der M)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Ω)
    (s : (DerivedCategory.singleFunctor (Modules U) 0).obj (dmModulePullbackObj hY hU F Ω) ⟶
      (dmStackDerivedPullback π hM hU).obj K)
    (x : dmExtGroup hM hT g K J 0) :
    let P := twoFibreProductStack π g
    let hP := dmStackFibreProduct_isDeligneMumford π g hU hM hT
    let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g
    let t : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd π g
    let e := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hT hP g t).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hP (twoFibreProductComm π g)).symm ≪≫
      dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hU hP π r
    let β := ((dmStackDerivedPullback r hU hP).map s ≫ e.inv.app K) ≫
      (dmStackDerivedPullback t hT hP).map x
    dmTraceKernel_test_differential π F g hM hU hY hT Ω J K hΩ s x =
      (dmTraceKernel_zero_map hY hU hP hT F r t Ω J hΩ β).exists.choose := by
  rfl

end HodgeAtoms.Stack
