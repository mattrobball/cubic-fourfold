module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_agreement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_models.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ideal_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.ideal_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ring_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.agreement_top.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SubterminalSheaves
import HodgeAtoms.Nodes.«def».c.square_zero_thickening.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.realization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ideal_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_top_ring_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_class_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_conormal_restrict.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
set_option backward.isDefEq.respectTransparency true

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Nodes.«def».c.square_zero_thickening
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)

/-- Compute the ideal section of a difference using its conormal class on the source chart. -/
theorem traceKernel_chart_ideal_difference {Y T T' : Scheme.{0}} (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (πP : StackInGroupoids.Hom P (schemeStack T))
    {X X' : AlgSpace.{0}} (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π))
    (f : StackInGroupoids.Hom (ofAlgSpace X') (schemeStack T'))
    (c : Cell(ofAlgSpace X, schemeStack T'; (r.vcomp πP).vcomp (schemeStackMap i), (algebraicSpaceStackMap j).vcomp f))
    (A : Charts X) (B : Charts X') (c₀ : A.object.V ⟶ B.object.V) :
    let k := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c₀ ≫ B.chart.hom)
    let gU := schemeChartToBase A (algebraicSpaceStackMap π)
    ∀ (d : Cell(schemeStack A.U, ofAlgSpace X'; A.toX.vcomp (algebraicSpaceStackMap j), (schemeStackMap k).vcomp B.toX))
      (b : B.U ⟶ T') [Flat b] (sq : IsPullback k gU b i) (hk : IsSquareZeroThickening k)
      (q : Cell(schemeStack B.U, schemeStack T'; schemeStackMap b, B.toX.vcomp f)),
    let hX := algebraicSpace_isDeligneMumford X
    let hX' := algebraicSpace_isDeligneMumford X'
    let jS := algebraicSpaceStackMap j
    let g := r.vcomp πP
    let I := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
    let J := inducedEtaleRingedToposMorphism jS hX' hX
    let F := inducedEtaleRingedToposMorphism f (SDM T') hX'
    let G := inducedEtaleRingedToposMorphism g (SDM T) hX
    let α₀ := (I.squareBaseRingMap J F G (etaleRingedToposSquareIso (SDM T) (SDM T') hX hX' (schemeStackMap i) f g jS c)).1
    ∀ μ, isConormalSectionMap I.structureMap J.structureMap G α₀ μ →
    let coeff := (etaleModuleCompIso πP r (SDM T) hP hX).inv.app (comparisonIdeal i) ≫ μ
    ∀ (pair : (sectionPairPresheaf jS B.object hX' hX).obj (op A.object)), pair.1 = c₀ →
    let v := fun x : Γ(B.U,⊤) =>
      (cotangentPulledBackRingSections J.geometric (𝟙 _)
        ((sectionPairsToEtaleInverseImage hX' hX jS B.object).hom.app (op A.object) pair)
        ((toSheafify _ (structurePresheaf (ofAlgSpace X').toSchPseudofunctor)).app (op B.object)
          (globalFunctionsMap B.chart.hom.hom ((representedGlobalSectionsEvaluation B.U).symm x))))
    let N := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let M := dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM T) hP πP (comparisonIdeal i))
    let hN := Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf
    ∀ (eJ : (restrictModuleToSchemeCharts X).obj M ≅ quasiCoherentPullback X T π N hN),
      isChartIdealRealization i hP πP X r π eπ eJ →
      ∀ (g l : B.U ⟶ Y) (W : Y.Opens) (hg : ⊤ ≤ g ⁻¹ᵁ W) (hl : ⊤ ≤ l ⁻¹ᵁ W)
          (x : Γ(Y,W)) (z : M.val.obj (op A.object)),
        let I := i.ker.comap b
        let a := ((Scheme.Modules.pullbackComp gU i).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackCongr sq.w.symm).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackComp k b).app i.ker.sheaf).inv ≫
          (Scheme.Modules.pullback k).map (i.ker.pullbackSheafHom b)
        ∀ (y : Γ(I.sheaf,⊤)),
        l.appLE W ⊤ hl x = g.appLE W ⊤ hg x + (show Γ(B.U,⊤) from I.sheafι.app ⊤ y) →
        let x₁ := v (l.appLE W ⊤ hl x)
        let x₂ := v (g.appLE W ⊤ hg x)
        J.structureMap.hom.app (op A.object) x₁ = J.structureMap.hom.app (op A.object) x₂ →
        (∀ s : (cotangentKernelInSourceRing J.structureMap).val.obj (op A.object),
          x₁ - x₂ = cotangentKernelSectionValue J.structureMap s →
          cotangentKernelSectionClass J.structureMap s = coeff.val.app (op A.object) z) →
        k.pullbackSections I.sheaf ⊤ y = a.app ⊤ (eJ.hom.val.app (op A) z).down := by
  intro k gU d b hflat sq hk q hX hX' jS g₀ I J F G α₀ μ hμ coeff pair hpair v N M hN eJ hreal
    g l W hg hl x z ideal a y hy x₁ x₂ he h
  refine traceKernel_chart_ideal_value i hi hP πP X r π eπ eJ hreal A k b sq hk g l W hg hl x z y hy ?_
  intro p n hn
  refine (traceKernel_chart_conormal_restrict i hi k hk hP πP j π r eπ f c A.toX B.toX d
    gU b sq.w.symm p q μ hμ).elim fun ψ hh => hh.elim fun hψ hnψ => ?_
  let K := inducedEtaleRingedToposMorphism (schemeStackMap k) (SDM B.U) (SDM A.U)
  let H := inducedEtaleRingedToposMorphism A.toX hX (SDM A.U)
  let L := inducedEtaleRingedToposMorphism B.toX hX' (SDM B.U)
  let β := J.squareBaseRingMap K L H (etaleRingedToposSquareIso hX hX' (SDM A.U) (SDM B.U)
    jS B.toX A.toX (schemeStackMap k) d)
  let t := (sectionPairsToEtaleInverseImage hX (SDM A.U) A.toX A.object).hom.app
    (op (OpenAt A.U ⊤)) (chartTopSectionPair X A)
  have tr := traceKernel_chart_top_ring_restriction j A B c₀ d pair hpair
  have val := traceKernel_chart_class_value J.structureMap K.structureMap H β.1 β.2 ψ hψ
    (squareZeroEtaleQuotient k hk).1 (squareZeroEtaleQuotient k hk).2 coeff t x₁ x₂ z he h
  rw [← hnψ, IsIso.inv_hom_id_assoc]
  exact val.trans (congrArg₂ (fun x y => x - y) (tr _) (tr _))

end HodgeAtoms.Stack
