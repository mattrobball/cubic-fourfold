module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_chart_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.difference_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_chart_transfer

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential_pull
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

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
set_option cleanup.letToHave false
/-- Transfer the test differential to the chart with its two projection comparisons. -/
theorem traceKernel_test_chart_tail {Y T U : Scheme.{0}} {L M : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom L M) (F₀ : StackInGroupoids.Hom L (schemeStack Y))
    (g₀ : StackInGroupoids.Hom (schemeStack T) M)
    (hM : IsDeligneMumford M) (hL : IsDeligneMumford L)
    (Ω : Modules (schemeStack Y)) (J : Modules (schemeStack T)) (K : Der M)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω) :
    let hY : IsDeligneMumford (schemeStack Y) := SDM Y
    let hT : IsDeligneMumford (schemeStack T) := SDM T
    let P := twoFibreProductStack π g₀
    let hP := dmStackFibreProduct_isDeligneMumford π g₀ hL hM hT
    let l : StackInGroupoids.Hom P L := TauCeti.Stack.twoFiberProduct.fst π g₀
    let t : StackInGroupoids.Hom P (schemeStack T) := TauCeti.Stack.twoFiberProduct.snd π g₀
    let A := (DerivedCategory.singleFunctor (Modules L) 0).obj (dmModulePullbackObj hY hL F₀ Ω)
    ∀ (s : A ⟶ (dmStackDerivedPullback π hM hL).obj K)
      (x : dmExtGroup hM hT g₀ K J 0)
    (X : AlgSpace.{0}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Y) (a : X ⟶ AlgSpace.ofScheme.obj T)
    (eg : Cell(ofAlgSpace X, schemeStack Y; r.vcomp (l.vcomp F₀), algebraicSpaceStackMap g))
    (ea : Cell(ofAlgSpace X, schemeStack T; r.vcomp t, algebraicSpaceStackMap a))
    (v : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X))
    (b : U ⟶ Y) (c : U ⟶ T)
    (eb : Cell(schemeStack U, schemeStack Y; v.vcomp (algebraicSpaceStackMap g), schemeStackMap b))
    (ec : Cell(schemeStack U, schemeStack T; v.vcomp (algebraicSpaceStackMap a), schemeStackMap c)),
    let hX := algebraicSpace_isDeligneMumford X
    let hU : IsDeligneMumford (schemeStack U) := SDM U
    let D := (DerivedCategory.singleFunctor (Modules (schemeStack Y)) 0).obj Ω
    let E := (DerivedCategory.singleFunctor (Modules (schemeStack T)) 0).obj J
    let φ := dmTraceKernel_test_differential π F₀ g₀ hM hL hY hT Ω J K hΩ s x
    let d := ((dmDerivedPullbackCompIso F₀ l hY hL hP).hom.app D ≫
      (dmStackDerivedPullback l hL hP).map (ringedToposSinglePullbackComparison
        (inducedEtaleRingedToposMorphism F₀ hY hL) 0 Ω))
    let m := chartPullbackComparisonHom hP (l.vcomp F₀) X r g eg Ω v b eb
    let n := chartPullbackComparisonHom hP t X r a ea J v c ec
    ∀ [_hn : IsIso n],
    let w := v.vcomp r
    let ef : Cell(schemeStack U, schemeStack Y; schemeStackMap b, w.vcomp (l.vcomp F₀)) :=
      (eb.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v eg.symm) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) v r (l.vcomp F₀)).symm
    let et : Cell(schemeStack U, schemeStack T; schemeStackMap c, w.vcomp t) :=
      (ec.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v ea.symm) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) v r t).symm
    let i := (dmEtaleDerivedTwoMorphism hY hU ef).app D ≪≫ (dmDerivedPullbackCompIso (l.vcomp F₀) w hY hP hU).app D
    let β := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (schemeStackMap b) hY hU) 0 Ω
    let γ := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (schemeStackMap c) hT hU) 0 J
    let H := dmStackDerivedPullback w hP hU
    let θ : Cell(schemeStack U, M; (w.vcomp l).vcomp π, (w.vcomp t).vcomp g₀) :=
      Bicategory.associator (B := SchPseudofunctor.{0}) w l π ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w (twoFibreProductComm π g₀) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) w t g₀).symm
    let e := (dmDerivedPullbackCompIso π (w.vcomp l) hM hL hU).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hM hU θ).hom.app K ≫
        (dmDerivedPullbackCompIso g₀ (w.vcomp t) hM hT hU).hom.app K
    let P₁ := (dmStackDerivedPullback g₀ hM hT).obj K
    let nt := dmEtaleDerivedTwoMorphism hT hU et
    let u := (dmDerivedPullbackCompIso g₀ (schemeStackMap c) hM hT hU).symm.app K
    ∀ {B : Der (schemeStack U)} (aΩ : B ⟶ (dmStackDerivedPullback (schemeStackMap b) hY hU).obj D)
      {J' : Modules (schemeStack U)} (dJ : dmModulePullbackObj hT hU (schemeStackMap c) J ⟶ J'),
      (aΩ ≫ i.hom ≫ H.map d ≫ (dmDerivedPullbackCompIso l w hL hP hU).inv.app A ≫
        (dmStackDerivedPullback (w.vcomp l) hL hU).map s ≫ e ≫ nt.inv.app P₁ ≫ u.hom) ≫
        u.inv ≫ (dmStackDerivedPullback (schemeStackMap c) hT hU).map x ≫ γ ≫
        (DerivedCategory.singleFunctor (Modules (schemeStack U)) 0).map dJ =
      (aΩ ≫ β) ≫ (DerivedCategory.singleFunctor (Modules (schemeStack U)) 0).map
        (m ≫ traceKernel_pull_twice hP hX hU r v φ ≫ inv n ≫ dJ) := by
  intro hY hT P hP l t A s x X r g a eg ea v b c eb ec hX hU D E φ d m n hn w ef et i β γ H θ e P₁ nt u B aΩ J' dJ
  have ht := traceKernel_test_chart_transfer (Y := Y) (T := T) (U := U) (L := L) (M := M)
    π F₀ g₀ hM hL Ω J K hΩ s x X r g a eg ea v b c eb ec
  exact traceKernel_difference_paste (DerivedCategory.singleFunctor (Modules (schemeStack U)) 0)
    m (traceKernel_pull_twice hP hX hU r v φ) (inv n) dJ aΩ β i.hom (H.map d)
    ((dmDerivedPullbackCompIso l w hL hP hU).inv.app A) ((dmStackDerivedPullback (w.vcomp l) hL hU).map s)
    (P := P₁) (Q := E) (T := dmStackDerivedPullback (schemeStackMap c) hT hU)
    (U := dmStackDerivedPullback (w.vcomp t) hT hU) e u nt x
    ((dmDerivedPullbackCompIso t w hT hP hU).app E) γ ht

end HodgeAtoms.Stack
