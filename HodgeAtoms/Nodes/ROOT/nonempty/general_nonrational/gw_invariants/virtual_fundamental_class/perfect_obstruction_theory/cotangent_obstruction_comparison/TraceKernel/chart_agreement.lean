module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_bf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_derivation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_perturbation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_perturbation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.coefficient_sections.api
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

/-- The chart comparison respects universal differentials. -/
abbrev isChartDifferentialRealization {Y S : Scheme.{0}} (z : Y ⟶ S)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (fP : StackInGroupoids.Hom P (schemeStack Y))
    (X : AlgSpace.{0}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f)) :=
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
    fun eΩ : ΩX ≅ Ωf =>
      (∃ modelΩ : uliftModulePresheaf.{1} Y.ringCatSheaf.obj (schemeDifferentialPair z).1.val ≅
          schemeEtaleZariskiModulePresheaf Y Ω,
        (∀ (W : Y.Opens) (u : Y.ringCatSheaf.obj.obj (op W)),
          modelΩ.hom.app (op W) (ULift.up ((schemeDifferentialPair z).2.d u)) =
            (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap z)
              (SDM S) (SDM Y)).structureMap).2.d
              (ringMapY.hom.app (op (opensY.functor.obj W)) (ULift.up u))) ∧
        isChartPullbackRealizationIso hP fP X r f ef
          (schemeDifferentialPair z).1 (schemeDifferentialPair_isQuasicoherent z) Ω modelΩ eΩ)

/-- The chart comparison is induced by the kernel and conormal maps. -/
abbrev isChartIdealRealization {T T' : Scheme.{0}} (i : T ⟶ T')
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (πP : StackInGroupoids.Hom P (schemeStack T))
    (X : AlgSpace.{0}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (π : X ⟶ AlgSpace.ofScheme.obj T)
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :=
    let J := comparisonIdeal i
    let hX := algebraicSpace_isDeligneMumford X
    let JX := (restrictModuleToSchemeCharts X).obj
      (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM T) hP πP J))
    let Jf := quasiCoherentPullback X T π
      ((Scheme.Modules.pullback i).obj i.ker.sheaf)
      (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
    let gI := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
    let A_i := (Sheaf.ringedInverseImage gI.geometric).obj
      (structureSheafCommRing (schemeStack T').toSchPseudofunctor)
    let invImg : Sheaf.RingedToposMorphism
        (structureSheafCommRing (schemeStack T').toSchPseudofunctor) A_i :=
      ⟨gI.geometric, 𝟙 A_i⟩
    let F_i := Sheaf.modulePullback.{1} _ _ invImg
    let G_i := Sheaf.modulePullback.{1} _ _ gI
    let IE := (normalChartEtaleModule T').obj i.ker.sheaf
    fun eJ : JX ≅ Jf =>
      (∃ (modelJ : uliftModulePresheaf.{1} T.ringCatSheaf.obj
            ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
            schemeEtaleZariskiModulePresheaf T J)
          (rT' : uliftModulePresheaf.{1} T'.ringCatSheaf.obj i.ker.sheaf.val ≅
            schemeEtaleZariskiModulePresheaf T' IE)
          (k : F_i.obj IE ≅ cotangentKernelInSourceRing.{1} gI.structureMap)
          (m : G_i.obj IE ⟶ J),
        isChartEtaleModuleComparison T' i.ker.sheaf IE rT' (𝟙 _) ∧
        isChartCotangentKernelComparison i k ∧ isChartConormalModuleMap i k m ∧
        isChartModulePullbackMap i i.ker.sheaf IE J rT' modelJ m ∧
        isChartPullbackRealizationIso hP πP X r π eπ
          ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) J modelJ eJ)

/-- The differential on the curve equals the derivation of the given lifts
after restriction to charts and the two canonical realizations. -/
abbrev traceKernelCurveMapAgreement
    {S Y T T' : Scheme.{0}} [IsAffine T] [IsAffine T']
    (z : Y ⟶ S) [Smooth z] (i : T ⟶ T') (hi : IsSquareZeroThickening i) (b' : T' ⟶ S)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y)) (πP : StackInGroupoids.Hom P (schemeStack T))
    {X X' : AlgSpace.{0}} (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T) (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map z = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :=
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (schemeStackMap z) (SDM S) (SDM Y)).structureMap).1
    let J := comparisonIdeal i
    let Lift := {k : X' ⟶ AlgSpace.ofScheme.obj Y //
      j ≫ k = f ∧ k ≫ AlgSpace.ofScheme.map z = π' ≫ AlgSpace.ofScheme.map b'}
    fun (g k : Lift) (φ : dmModulePullbackObj (SDM Y) hP fP Ω ⟶ dmModulePullbackObj (SDM T) hP πP J) =>
    let G := modulePullback (structureSheafCommRing P.toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism r hP (algebraicSpace_isDeligneMumford X))
    let hX := algebraicSpace_isDeligneMumford X
    let RC : Sheaf (Et X) CommRingCat.{1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let ΩX : SheafOfModules.{1} (ringCatSheaf RC) := (restrictModuleToSchemeCharts X).obj
      (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Y) hP fP Ω))
    let JX : SheafOfModules.{1} (ringCatSheaf RC) := (restrictModuleToSchemeCharts X).obj
      (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM T) hP πP J))
    let Ωf : SheafOfModules.{1} (ringCatSheaf RC) := quasiCoherentPullback X Y f (schemeDifferentialPair z).1
      (schemeDifferentialPair_isQuasicoherent z)
    let Jf : SheafOfModules.{1} (ringCatSheaf RC) := quasiCoherentPullback X T π
      ((Scheme.Modules.pullback i).obj i.ker.sheaf)
      (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
    ∀ (eΩ : ΩX ≅ Ωf) (eJ : JX ≅ Jf),
      isChartDifferentialRealization z hP fP X r f ef eΩ →
      isChartIdealRealization i hP πP X r π eπ eJ →
      ∀ δ : 𝟙_ (SheafOfModules.{1} (ringCatSheaf RC)) ⟶ (ihom Ωf).obj Jf,
        (∀ A, fixedSourceChartPerturbation i hi b' z j π π' sq f hf
          g k A
          (δ.val.app (op A) (1 : (O X).obj.obj (op A)))) →
        (restrictModuleToSchemeCharts X).map (G.map φ) ≫ eJ.hom =
          eΩ.hom ≫ (ρ_ Ωf).inv ≫ MonoidalCategory.whiskerLeft Ωf δ ≫ (ihom.ev Ωf).app Jf

/-- A realized differential gives the desired coefficient on every chart. -/
theorem traceKernel_chart_agreement
    {S Y T T' : Scheme.{0}} [IsAffine T] [IsAffine T']
    (z : Y ⟶ S) [Smooth z] (i : T ⟶ T') (hi : IsSquareZeroThickening i) (b' : T' ⟶ S)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y)) (πP : StackInGroupoids.Hom P (schemeStack T))
    {X X' : AlgSpace.{0}} (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T) (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map z = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (schemeStackMap z) (SDM S) (SDM Y)).structureMap).1
    let J := comparisonIdeal i
    let Lift := {k : X' ⟶ AlgSpace.ofScheme.obj Y //
      j ≫ k = f ∧ k ≫ AlgSpace.ofScheme.map z = π' ≫ AlgSpace.ofScheme.map b'}
    let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y)))
    ∀ (_flat : HoldsViaSome @Flat π'.hom)
      (coeff : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY J ≅
        fixedSourceChartCoefficientModule i b' z X π f hf),
      isEvaluationCoefficientIso z i b' hP fP πP X π f hf r ef eπ coeff →
    ∀ (torsor : AddTorsor (Sheaf.H ((SheafOfModules.toSheaf (O X)).obj
        (fixedSourceChartCoefficientModule i b' z X π f hf)) 0) Lift),
      fixedSourceGlobalLiftTorsorActionLaw i hi b' z j π π' sq f hf torsor →
    ∀ (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω),
    ∀ (g k : Lift) (φ : dmModulePullbackObj (SDM Y) hP fP Ω ⟶ dmModulePullbackObj (SDM T) hP πP J),
    traceKernelCurveMapAgreement z i hi b' hP fP πP r j π π' sq f hf ef eπ g k φ →
    let G := modulePullback (structureSheafCommRing P.toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism r hP (algebraicSpace_isDeligneMumford X))
    let σ := dmTraceKernel_chart_derivation (SDM Y) (SDM T) hP fP πP X r Ω J hΩ
      ((restrictModuleToSchemeCharts X).map (G.map φ))
    ∀ V, fixedSourceChartPerturbation i hi b' z j π π' sq f hf g k V
      (((SheafOfModules.toSheaf (O X)).mapIso coeff).hom.hom.app (op V)
        (σ.val.app (op V) (1 : (O X).obj.obj (op V)))) := by
  intro Ω J Lift TY flat coeff hco torsor law hΩ g k φ hag G σ
  obtain ⟨eΩ, eJ, he, hΩr, hJr⟩ :=
    (isEvaluationCoefficientIso_iff z i b' hP fP πP X π f hf r ef eπ coeff).mp hco
  obtain ⟨δ, hδ⟩ := fixedSourceChartPerturbation_exists i hi b' z j π π' sq flat f hf torsor law g k
  have hd := hag eΩ eJ hΩr hJr δ hδ
  have hs := (dmTraceKernel_chart_derivation_spec (SDM Y) (SDM T) hP fP πP X
    r Ω J hΩ ((restrictModuleToSchemeCharts X).map (G.map φ)) σ).mp rfl
  have hσ := traceKernel_chart_curry eΩ eJ coeff _ _ σ δ he hs hd
  intro V
  have hV := hδ V
  rw [← hσ] at hV
  exact hV

end HodgeAtoms.Stack
