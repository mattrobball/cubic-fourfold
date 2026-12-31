module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_differential_model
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
set_option cleanup.letToHave false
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

open HodgeAtoms.Nodes.«def».c.square_zero_thickening

local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

/-- Canonical chart differential: with the comparison fixed as
`chartPullbackComparisonHom`, a realized differential on a subchart carries
the pullback of a universal differential to the point value of the
corresponding étale differential. -/
theorem traceKernel_chart_differential_canonical {Y S : Scheme.{0}} (z : Y ⟶ S)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (fP : StackInGroupoids.Hom P (schemeStack Y))
    (X : AlgSpace.{0}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f)) :
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (schemeStackMap z) (SDM S) (SDM Y)).structureMap).1
    let hX := algebraicSpace_isDeligneMumford X
    let ΩX := (restrictModuleToSchemeCharts X).obj
      (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Y) hP fP Ω))
    let Ωf := quasiCoherentPullback X Y f (schemeDifferentialPair z).1
      (schemeDifferentialPair_isQuasicoherent z)
    let εY := SchemeEtaleZariski.etaleZariskiRingedToposMorphism Y
    let ringMapY := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      εY.geometric).homEquiv _ _ εY.structureMap
    let opensY : Y.Opens ≌ AsSmall.{1} Y.Opens := AsSmall.equiv
    ∀ (eΩ : ΩX ≅ Ωf), isChartDifferentialRealization z hP fP X r f ef eΩ →
    let N := (schemeDifferentialPair z).1
    let hN := schemeDifferentialPair_isQuasicoherent z
  let M : DifferentialStackModules (ofAlgSpace X) :=
    dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Y) hP fP Ω)
  ∀ (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)),
    let gU := schemeChartToBase U (algebraicSpaceStackMap f)
    let MU := dmModulePullbackObj hX (SDM U.U) U.toX M
    ∃ (eComp : Cell(schemeStack U.U, schemeStack Y;
        U.toX.vcomp (algebraicSpaceStackMap f), schemeStackMap gU))
      (rU : @Iso (PresheafOfModules.{1} U.U.ringCatSheaf.obj) _
        (uliftModulePresheaf.{1} U.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback gU).obj N).val)
        (schemeEtaleZariskiModulePresheaf U.U MU)),
      isChartPullbackSectionAgreement X f N hN M eΩ U rU ∧
      let ι := inducedEtaleRingedToposMorphism (schemeStackMap gU) (SDM Y) (SDM U.U)
      let m := chartPullbackComparisonHom hP fP X r f ef Ω U.toX gU eComp
      ∀ (W : Y.Opens) (hW : ⊤ ≤ gU ⁻¹ᵁ W),
        ∃ p : (ι.geometric.L.obj ((presheafToSheaf
          (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type (1))).obj
          (yoneda.obj (OpenAt Y W)))).obj.obj (op (OpenAt U.U ⊤)),
        ∀ x : Γ(Y,W),
        HEq (rU.hom.app (op ⊤) (ULift.up (gU.pullbackSectionsLE N W ⊤ hW ((schemeDifferentialPair z).2.d x))))
          ((m.val.app (op (OpenAt U.U ⊤))).hom
            (modulePullbackPointValue ι Ω p
              (cast (etaleZariskiDirectImage_obj_eq_top Y Ω W) ((sheafDifferentialPair
                (inducedEtaleRingedToposMorphism (schemeStackMap z) (SDM S) (SDM Y)).structureMap).2.d
                (ringMapY.hom.app (op (opensY.functor.obj W)) (ULift.up x)))))) := by
  intro Ω hX ΩX Ωf εY ringMapY opensY eΩ he N hN M U gU MU
  obtain ⟨c, s, ha, m, hm, hgen⟩ :=
    traceKernel_chart_differential_model z hP fP X r f ef eΩ he U
  have h := eq_of_heq hm
  subst h
  exact ⟨c, s, ha, hgen⟩

end HodgeAtoms.Stack
