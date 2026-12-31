module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ideal_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_differential_canonical
import HodgeAtoms.Nodes.«def».c.square_zero_thickening.api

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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.bf_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_models.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_differential_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.ideal_difference
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericStalkCriterion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ideal_apply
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
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback


attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
open HodgeAtoms.SchemeEtaleZariski
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

/-- Pointwise equality of the differential and the difference of the lifts on one chart. -/
def traceKernel_chart_point_formula
    {S Y T T' : Scheme.{0}} [IsAffine T] [IsAffine T']
    (z : Y ⟶ S) [Smooth z] (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y)) (πP : StackInGroupoids.Hom P (schemeStack T))
    {X : AlgSpace.{0}} (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :=
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (schemeStackMap z) (SDM S) (SDM Y)).structureMap).1
    let J := comparisonIdeal i
    fun (φ : dmModulePullbackObj (SDM Y) hP fP Ω ⟶ dmModulePullbackObj (SDM T) hP πP J) =>
      let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
    fun (A : ChartsX) =>
    let πA := schemeChartToBase A (algebraicSpaceStackMap π)
    let fA := schemeChartToBase A (algebraicSpaceStackMap f)
    fun {V : Scheme.{0}} (jA : A.U ⟶ V) (πA' : V ⟶ T')
      (hsq : IsPullback jA πA πA' i) (hjA : IsSquareZeroThickening jA)
      (gA kA : V ⟶ Y) =>
      fun (U : Y.Opens) (x : Γ(Y,U)) =>
      let hX := algebraicSpace_isDeligneMumford X
      let F := inducedEtaleRingedToposMorphism (schemeStackMap fA) (SDM Y) (SDM A.U)
      let G := inducedEtaleRingedToposMorphism (schemeStackMap gA) (SDM Y) (SDM V)
      let K := inducedEtaleRingedToposMorphism (schemeStackMap kA) (SDM Y) (SDM V)
      let gi := inducedEtaleRingedToposMorphism (schemeStackMap jA) (SDM V) (SDM A.U)
      let d := squareZeroEtaleCoefficientMap hi hjA hsq.w.symm
      let jpt := (exists_chartPullbackPoint jA ⊤).choose
      let inclusion := (cotangentSquareZeroKernel_existsUnique gi.structureMap
        (squareZeroEtaleQuotient jA hjA).1 (squareZeroEtaleQuotient jA hjA).2).exists.choose
      let b₀ := ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism Y)).hom.app
        (op (AsSmall.equiv.functor.obj U))).hom (ULift.up x)
      let εY := etaleZariskiRingedToposMorphism Y
      let ringMapY := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        εY.geometric).homEquiv _ _ εY.structureMap
      ∀ (cΩ : Cell(schemeStack A.U,schemeStack Y; A.toX.vcomp (algebraicSpaceStackMap f), schemeStackMap fA))
        (cJ : Cell(schemeStack A.U,schemeStack T; A.toX.vcomp (algebraicSpaceStackMap π), schemeStackMap πA)),
      let mΩ := chartPullbackComparisonHom hP fP X r f ef Ω A.toX fA cΩ
      let mJ := chartPullbackComparisonHom hP πP X r π eπ J A.toX πA cJ
      ∀ [_hn : IsIso mJ],
      let w := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism A.toX hX (SDM A.U))).map
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism r hP hX)).map φ)
      ∀ pΩ : (F.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type 1)).obj
        (yoneda.obj (OpenAt Y U)))).obj.obj (op (OpenAt A.U ⊤)),
      let xΩ := modulePullbackPointValue F Ω pΩ
        (cast (etaleZariskiDirectImage_obj_eq_top Y Ω U) ((sheafDifferentialPair
          (inducedEtaleRingedToposMorphism (schemeStackMap z) (SDM S) (SDM Y)).structureMap).2.d
          (ringMapY.hom.app (op (AsSmall.equiv.functor.obj U)) (ULift.up x))))
      let v := ((mΩ ≫ w ≫ inv mJ ≫ d).val.app (op (OpenAt A.U ⊤))).hom xΩ
    ∀ (p : (G.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type 1)).obj
        (yoneda.obj (OpenAt Y U)))).obj.obj (op (OpenAt V ⊤)))
      (r : (K.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type 1)).obj
        (yoneda.obj (OpenAt Y U)))).obj.obj (op (OpenAt V ⊤))),
      (inclusion.val.app (op (OpenAt A.U ⊤))).hom v =
        cotangentPulledBackRingSections gi.geometric (𝟙 _) jpt
          (cotangentPulledBackRingSections K.geometric K.structureMap r b₀) -
        cotangentPulledBackRingSections gi.geometric (𝟙 _) jpt
          (cotangentPulledBackRingSections G.geometric G.structureMap p b₀)

/-- Test the chart equation on a single generator. -/
theorem traceKernel_chart_generator_equation
    {S Y T T' : Scheme.{0}} [IsAffine T] [IsAffine T']
    (z : Y ⟶ S) [Smooth z] (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y)) (πP : StackInGroupoids.Hom P (schemeStack T))
    {X : AlgSpace.{0}} (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (schemeStackMap z) (SDM S) (SDM Y)).structureMap).1
    let J := comparisonIdeal i
    ∀ (φ : dmModulePullbackObj (SDM Y) hP fP Ω ⟶ dmModulePullbackObj (SDM T) hP πP J),
    let hX := algebraicSpace_isDeligneMumford X
    let R := restrictModuleToSchemeCharts X
    let w₀ := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism r hP hX)).map φ
    let N := (schemeDifferentialPair z).1
    let N' := (Scheme.Modules.pullback i).obj i.ker.sheaf
    ∀ (eΩ : R.obj (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Y) hP fP Ω)) ≅
        quasiCoherentPullback X Y f N (schemeDifferentialPair_isQuasicoherent z))
      (eJ : R.obj (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM T) hP πP J)) ≅
        quasiCoherentPullback X T π N' (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)),
    isChartDifferentialRealization z hP fP X r f ef eΩ →
    isChartIdealRealization i hP πP X r π eπ eJ →
      let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
    ∀ (A : ChartsX),
    let πA := schemeChartToBase A (algebraicSpaceStackMap π)
    let fA := schemeChartToBase A (algebraicSpaceStackMap f)
    ∀ {V : Scheme.{0}} (jA : A.U ⟶ V) (πA' : V ⟶ T') [Flat πA']
      (hsq : IsPullback jA πA πA' i) (hjA : IsSquareZeroThickening jA)
      (gA kA : V ⟶ Y),
      ∀ (U : Y.Opens) (x : Γ(Y,U)) (h : ⊤ ≤ fA ⁻¹ᵁ U),
      ∀ (hg : ⊤ ≤ gA ⁻¹ᵁ U) (hk : ⊤ ≤ kA ⁻¹ᵁ U),
      traceKernel_chart_point_formula z i hi hP fP πP r π f ef eπ φ A jA πA' hsq hjA gA kA U x →
      let comparison := ((Scheme.Modules.pullbackComp πA i).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackCongr hsq.w.symm).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackComp jA πA').app i.ker.sheaf).inv ≫
          (Scheme.Modules.pullback jA).map (i.ker.pullbackSheafHom πA')
      let l := eΩ.inv ≫ R.map w₀ ≫ eJ.hom
      let z₀ := fA.pullbackSectionsLE N U ⊤ h ((schemeDifferentialPair z).2.d x)
      let I := i.ker.comap πA'
      ∀ (s : Γ(I.sheaf,⊤)),
        kA.appLE U ⊤ hk x = gA.appLE U ⊤ hg x + (show Γ(V, ⊤) from I.sheafι.app ⊤ s) →
        jA.pullbackSections I.sheaf ⊤ s =
          comparison.app ⊤ ((l.val.app (op A) (ULift.up z₀)).down) := by
  refine fun φ eΩ eJ hΩr hJr A V jA πA' flat hsqB hjA gA kA W x hfB hg hk H v hv => ?_
  obtain ⟨cΩ,sΩ,hsΩ,hgen⟩ :=
    traceKernel_chart_differential_canonical z hP fP X r f ef eΩ hΩr A
  obtain ⟨pΩ,hpΩ⟩ := hgen W hfB
  have hiC := ((isSquareZeroThickening_iff i).mp hi).1
  obtain ⟨modelJ,cJ,sJ,hmodel,hsJ,hmJp⟩ := traceKernel_chart_ideal_model i hP πP X r π eπ eJ hJr A
  have hn := isIso_chartPullbackComparisonHom hP πP X r π eπ (comparisonIdeal i) A.toX _ cJ
  have hj := ((isSquareZeroThickening_iff _).mp hjA).1
  refine traceKernel_chart_ideal_apply i hi X f π (schemeDifferentialPair_isQuasicoherent z)
    ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism r hP (algebraicSpace_isDeligneMumford X))).map φ)
    A eΩ eJ sΩ sJ hsΩ hsJ _ _ hsqB hjA modelJ hmodel (chartPullbackComparisonHom hP πP X r π eπ (comparisonIdeal i) A.toX _ cJ) hmJp _ _ (hpΩ x)
    _ _ W hg hk x v hv ?_
  exact @H cΩ cJ hn pΩ

/-- A pointwise difference formula for the twice pulled differential implies
the chart agreement on the fixed curve. -/
theorem traceKernel_curve_chart_criterion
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
    ∀ (_flat : HoldsViaSome @Flat π'.hom) (g k : Lift) (φ : dmModulePullbackObj (SDM Y) hP fP Ω ⟶ dmModulePullbackObj (SDM T) hP πP J),
      let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
      let p := AlgSpace.ofScheme.map z
      let X₀ := Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
      let X₁ := Over.mk (π' ≫ AlgSpace.ofScheme.map b')
      let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
      let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
        change j ≫ π' ≫ AlgSpace.ofScheme.map b' = π ≫ AlgSpace.ofScheme.map (i ≫ b')
        rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc, sq.w])
      let hj := squareZeroBaseChange_nilpotent i hi j π π' sq
      let restrictLifts := Equiv.ofBijective _ (HodgeAtoms.sheaf_of_local_lifts p f₀ j₀ hj).2
      let asOver (g : Lift) : {g' : X₁ ⟶ Over.mk p // j₀ ≫ g' = f₀} :=
        ⟨Over.homMk g.val g.property.2, Over.OverMorphism.ext g.property.1⟩
      let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
      let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
      let lift := invariance.choose
      let c := invariance.choose_spec.choose_spec.choose_spec.choose
      (∀ (A : ChartsX) (_aff : IsAffine A.U),
      let A' := lift.functor.obj A
      let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
      let _πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
      let _πA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
      let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
      let asScheme (l : L.obj.obj (op A)) :=
        AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
      let gA := asScheme ((restrictLifts (asOver g)).val (op A))
      let kA := asScheme ((restrictLifts (asOver k)).val (op A))
      ∀ (U : Y.Opens) (x : Γ(Y,U)) (_h : ⊤ ≤ fA ⁻¹ᵁ U),
      ∀ (_hg : ⊤ ≤ gA ⁻¹ᵁ U) (_hk : ⊤ ≤ kA ⁻¹ᵁ U),
      let hs := localLift_chartCompatibility i hi b' z j π π' sq f hf A
      traceKernel_chart_point_formula z i hi hP fP πP r π f ef eπ φ A jA _πA' hs.1 hs.2.1 gA kA U x) →
      traceKernelCurveMapAgreement z i hi b' hP fP πP r j π π' sq f hf ef eπ g k φ := by
  refine fun flat g k φ H eΩ eJ hΩr hJr δ hδ => ?_
  apply (cancel_epi eΩ.inv).mp
  rw [Iso.inv_hom_id_assoc]
  refine traceKernel_affine_compare i hi b' z j π π' sq f hf flat g k _ δ hδ ?_
  refine fun A aff W x hfB hg hk v hv => ?_
  have hsqB := localLift_chartCompatibility i hi b' z j π π' sq f hf A
  let invB := exists_algebraic_space_etale_nilpotent_thickening_lift j
    (squareZeroBaseChange_nilpotent i hi j π π' sq)
  have hflat := chartProjection_flat π' flat (invB.choose.functor.obj A)
  exact traceKernel_chart_generator_equation z i hi hP fP πP r π f ef eπ φ eΩ eJ hΩr hJr A
    _ _ hsqB.1 hsqB.2.1 _ _ W x hfB hg hk (H A aff W x hfB hg hk) v hv

end HodgeAtoms.Stack
