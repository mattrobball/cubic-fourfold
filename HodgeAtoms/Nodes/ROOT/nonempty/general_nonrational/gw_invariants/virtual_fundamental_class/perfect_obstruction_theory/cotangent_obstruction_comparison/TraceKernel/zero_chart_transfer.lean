module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_representative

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

theorem traceKernel_zero_chart_transfer
    {Y T U : Scheme.{0}} {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    {L : StackInGroupoids.{0}} (hL : IsDeligneMumford L)
    (F₀ : StackInGroupoids.Hom L (schemeStack Y)) (l : StackInGroupoids.Hom P L)
    (t : StackInGroupoids.Hom P (schemeStack T))
    (X : AlgSpace.{0}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Y) (a : X ⟶ AlgSpace.ofScheme.obj T)
    (eg : Cell(ofAlgSpace X, schemeStack Y; r.vcomp (l.vcomp F₀), algebraicSpaceStackMap g))
    (ea : Cell(ofAlgSpace X, schemeStack T; r.vcomp t, algebraicSpaceStackMap a))
    (Ω : Modules (schemeStack Y)) (J : Modules (schemeStack T))
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω)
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
    let A := (DerivedCategory.singleFunctor (Modules L) 0).obj
      (dmModulePullbackObj hY hL F₀ Ω)
    ∀ (x : (dmStackDerivedPullback l hL hP).obj A ⟶ (dmStackDerivedPullback t hT hP).obj E),
    let φ := (dmTraceKernel_zero_map hY hL hP hT F₀ l t Ω J hΩ x).exists.choose
    let d := ((dmDerivedPullbackCompIso F₀ l hY hL hP).hom.app D ≫
      (dmStackDerivedPullback l hL hP).map (ringedToposSinglePullbackComparison
        (inducedEtaleRingedToposMorphism F₀ hY hL) 0 Ω)) ≫ x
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
    let j := (dmEtaleDerivedTwoMorphism hT hU et).app E ≪≫ (dmDerivedPullbackCompIso t w hT hP hU).app E
    let β := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (schemeStackMap b) hY hU) 0 Ω
    let γ := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (schemeStackMap c) hT hU) 0 J
    β ≫ (DerivedCategory.singleFunctor (Modules (schemeStack U)) 0).map (m ≫ traceKernel_pull_twice hP hX hU r v φ ≫ inv n) =
      i.hom ≫ (dmStackDerivedPullback w hP hU).map d ≫ j.inv ≫ γ := by
  dsimp only
  refine fun x hn => ?_
  exact @traceKernel_chart_transfer Y T U P hP (l.vcomp F₀) t X r g a eg ea Ω J v b c eb ec
    (dmTraceKernel_zero_map (SDM Y) hL hP (SDM T) F₀ l t Ω J hΩ x).exists.choose
    (((dmDerivedPullbackCompIso F₀ l (SDM Y) hL hP).hom.app
        ((DerivedCategory.singleFunctor (Modules (schemeStack Y)) 0).obj Ω) ≫
      (dmStackDerivedPullback l hL hP).map (ringedToposSinglePullbackComparison
        (inducedEtaleRingedToposMorphism F₀ (SDM Y) hL) 0 Ω)) ≫ x)
    (traceKernel_zero_map_representation (SDM Y) hL hP (SDM T) F₀ l t Ω J hΩ x) hn

end HodgeAtoms.Stack
