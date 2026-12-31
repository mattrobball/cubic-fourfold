module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_single_assoc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.iterated_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans



open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency true

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


attribute [local irreducible] HodgeAtoms.Stack.inducedEtaleRingedToposMorphism HodgeAtoms.Stack.inducedEtaleGeometricMorphism
universe u


/-- Pull a map of modules back successively to a curve and a chart. -/
def traceKernel_pull_twice {P X U : StackInGroupoids.{u}}
    (hP : IsDeligneMumford P) (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (r : StackInGroupoids.Hom X P) (v : StackInGroupoids.Hom U X)
    {A B : Modules P} (φ : A ⟶ B) :
    dmModulePullbackObj hX hU v (dmModulePullbackObj hP hX r A) ⟶
      dmModulePullbackObj hX hU v (dmModulePullbackObj hP hX r B) :=
  (modulePullback _ _ (inducedEtaleRingedToposMorphism v hX hU)).map
    ((modulePullback _ _ (inducedEtaleRingedToposMorphism r hP hX)).map φ)

set_option backward.isDefEq.respectTransparency false

/-- The two single-complex comparisons transport a derived representative
to the direct pullbacks on a chart. -/
theorem traceKernel_direct_transfer
    {Y T U X P : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hU : IsDeligneMumford U) (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (t : StackInGroupoids.Hom P T)
    (r : StackInGroupoids.Hom X P) (v : StackInGroupoids.Hom U X)
    (b : StackInGroupoids.Hom U Y) (c : StackInGroupoids.Hom U T)
    (ef : Cell(U, Y; b, (v.vcomp r).vcomp f)) (et : Cell(U, T; c, (v.vcomp r).vcomp t))
    (Ω : Modules Y) (J : Modules T)
    (m : dmModulePullbackObj hY hU b Ω ⟶ dmModulePullbackObj hX hU v
      (dmModulePullbackObj hP hX r (dmModulePullbackObj hY hP f Ω)))
    (n : dmModulePullbackObj hT hU c J ⟶ dmModulePullbackObj hX hU v
      (dmModulePullbackObj hP hX r (dmModulePullbackObj hT hP t J))) [hn : IsIso n] :
    let D := (DerivedCategory.singleFunctor (Modules Y) 0).obj Ω
    let E := (DerivedCategory.singleFunctor (Modules T) 0).obj J
    let F := inducedEtaleRingedToposMorphism f hY hP
    let G := inducedEtaleRingedToposMorphism t hT hP
    let w := v.vcomp r
    let i := (dmEtaleDerivedTwoMorphism hY hU ef).app D ≪≫ (dmDerivedPullbackCompIso f w hY hP hU).app D
    let j := (dmEtaleDerivedTwoMorphism hT hU et).app E ≪≫ (dmDerivedPullbackCompIso t w hT hP hU).app E
    let β := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism b hY hU) 0 Ω
    let γ := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism c hT hU) 0 J
    let V := inducedEtaleRingedToposMorphism r hP hX
    let W := inducedEtaleRingedToposMorphism v hX hU
    let R := ringedToposTotalLeftPullback _ _ V
    let L := ringedToposTotalLeftPullback _ _ W
    let S := DerivedCategory.singleFunctor (Modules U) 0
    let e := dmDerivedPullbackCompIso r v hP hX hU
    β ≫ S.map m = i.hom ≫ e.hom.app ((dmStackDerivedPullback f hY hP).obj D) ≫
      L.map (R.map (ringedToposSinglePullbackComparison F 0 Ω) ≫
        ringedToposSinglePullbackComparison V 0 (dmModulePullbackObj hY hP f Ω)) ≫
        ringedToposSinglePullbackComparison W 0 (dmModulePullbackObj hP hX r (dmModulePullbackObj hY hP f Ω)) →
    γ ≫ S.map n = j.hom ≫ e.hom.app ((dmStackDerivedPullback t hT hP).obj E) ≫
      L.map (R.map (ringedToposSinglePullbackComparison G 0 J) ≫
        ringedToposSinglePullbackComparison V 0 (dmModulePullbackObj hT hP t J)) ≫
        ringedToposSinglePullbackComparison W 0 (dmModulePullbackObj hP hX r (dmModulePullbackObj hT hP t J)) →
    ∀ (φ : dmModulePullbackObj hY hP f Ω ⟶ dmModulePullbackObj hT hP t J)
      (d : (dmStackDerivedPullback f hY hP).obj D ⟶ (dmStackDerivedPullback t hT hP).obj E),
    ringedToposSinglePullbackComparison F 0 Ω ≫ (DerivedCategory.singleFunctor _ 0).map φ =
      d ≫ ringedToposSinglePullbackComparison G 0 J →
    β ≫ S.map (m ≫ traceKernel_pull_twice hP hX hU r v φ ≫ inv n) =
      i.hom ≫ (dmStackDerivedPullback w hP hU).map d ≫ j.inv ≫ γ := by
  intro D E F G w i j β γ V W R L S e hm hn' φ d hd
  exact @traceKernel_iterated_transfer P X U hP hX hU r v
    (dmModulePullbackObj hY hP f Ω) (dmModulePullbackObj hT hP t J)
    _ _ (ringedToposSinglePullbackComparison F 0 Ω)
    (ringedToposSinglePullbackComparison G 0 J) φ d hd
    (dmModulePullbackObj hY hU b Ω)
    (dmModulePullbackObj hT hU c J) _ _ β γ i j m n hn hm hn'

/-- Transport a representative of a map of two pullbacks to a scheme chart. -/
theorem traceKernel_chart_transfer
    {Y T U : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P (schemeStack Y))
    (t : StackInGroupoids.Hom P (schemeStack T))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Y) (a : X ⟶ AlgSpace.ofScheme.obj T)
    (eg : Cell(ofAlgSpace X, schemeStack Y; r.vcomp f, algebraicSpaceStackMap g))
    (ea : Cell(ofAlgSpace X, schemeStack T; r.vcomp t, algebraicSpaceStackMap a))
    (Ω : Modules (schemeStack Y)) (J : Modules (schemeStack T))
    (v : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X))
    (b : U ⟶ Y) (c : U ⟶ T)
    (eb : Cell(schemeStack U, schemeStack Y; v.vcomp (algebraicSpaceStackMap g), schemeStackMap b))
    (ec : Cell(schemeStack U, schemeStack T; v.vcomp (algebraicSpaceStackMap a), schemeStackMap c)) :
    let hX := algebraicSpace_isDeligneMumford X
    let hU : IsDeligneMumford (schemeStack U) := SDM U
    let hY : IsDeligneMumford (schemeStack Y) := SDM Y
    let hT : IsDeligneMumford (schemeStack T) := SDM T
    let D := (DerivedCategory.singleFunctor (Modules (schemeStack Y)) 0).obj Ω
    let E := (DerivedCategory.singleFunctor (Modules (schemeStack T)) 0).obj J
    let F := inducedEtaleRingedToposMorphism (X := schemeStack Y) (X' := P) f hY hP
    let G := inducedEtaleRingedToposMorphism (X := schemeStack T) (X' := P) t hT hP
    ∀ (φ : dmModulePullbackObj hY hP f Ω ⟶ dmModulePullbackObj hT hP t J)
      (d : (dmStackDerivedPullback f hY hP).obj D ⟶ (dmStackDerivedPullback t hT hP).obj E),
    ringedToposSinglePullbackComparison F 0 Ω ≫ (DerivedCategory.singleFunctor _ 0).map φ =
      d ≫ ringedToposSinglePullbackComparison G 0 J →
    let m := chartPullbackComparisonHom hP f X r g eg Ω v b eb
    let n := chartPullbackComparisonHom hP t X r a ea J v c ec
    ∀ [_hn : IsIso n],
    let w := v.vcomp r
    let ef : Cell(schemeStack U, schemeStack Y; schemeStackMap b, w.vcomp f) :=
      (eb.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) v eg.symm) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) v r f).symm
    let et : Cell(schemeStack U, schemeStack T; schemeStackMap c, w.vcomp t) :=
      (ec.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) v ea.symm) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) v r t).symm
    let i := (dmEtaleDerivedTwoMorphism hY hU ef).app D ≪≫ (dmDerivedPullbackCompIso f w hY hP hU).app D
    let j := (dmEtaleDerivedTwoMorphism hT hU et).app E ≪≫ (dmDerivedPullbackCompIso t w hT hP hU).app E
    let β := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (schemeStackMap b) hY hU) 0 Ω
    let γ := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (schemeStackMap c) hT hU) 0 J
    β ≫ (DerivedCategory.singleFunctor (Modules (schemeStack U)) 0).map (m ≫ traceKernel_pull_twice hP hX hU r v φ ≫ inv n) =
      i.hom ≫ (dmStackDerivedPullback w hP hU).map d ≫ j.inv ≫ γ := by
  dsimp only
  intro φ d hd hn
  exact @traceKernel_direct_transfer (schemeStack Y) (schemeStack T) (schemeStack U)
    (ofAlgSpace X) P (SDM Y) (SDM T) (SDM U) (algebraicSpace_isDeligneMumford X) hP
    f t r v (schemeStackMap b) (schemeStackMap c)
    ((eb.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) v eg.symm) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) v r f).symm)
    ((ec.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) v ea.symm) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) v r t).symm)
    Ω J (chartPullbackComparisonHom hP f X r g eg Ω v b eb)
    (chartPullbackComparisonHom hP t X r a ea J v c ec) hn
    (traceKernel_chart_single_assoc hP f X r g eg Ω v b eb)
    (traceKernel_chart_single_assoc hP t X r a ea J v c ec) φ d hd

end HodgeAtoms.Stack
