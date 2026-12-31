module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_differential_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_differential_canonical
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ideal_value
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SubterminalSheaves
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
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

/-- A differential pulled back along the composite has the prescribed chart value on a target open. -/
theorem traceKernel_chart_open_generator {Y S : Scheme.{0}} (z : Y ⟶ S)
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
    ∀ (F : StackInGroupoids.Hom (ofAlgSpace X) (schemeStack Y))
      (κ : Cell(ofAlgSpace X, schemeStack Y; F, r.vcomp fP)),
    let G := inducedEtaleRingedToposMorphism F (SDM Y) hX
    let a := (etaleModuleTwoIso κ (SDM Y) hX).app Ω
    let b := (etaleModuleCompIso fP r (SDM Y) hP hX).app Ω
    ∀ (W : Y.Opens) (hW : ⊤ ≤ gU ⁻¹ᵁ W)
      (p : (G.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type (1))).obj
        (yoneda.obj (OpenAt Y W)))).obj.obj (op U.object))
      (x : Γ(Y,W)),
      let t := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
        (schemeStackMap z) (SDM S) (SDM Y)).structureMap).2.d
        (ringMapY.hom.app (op (opensY.functor.obj W)) (ULift.up x))
      eΩ.hom.val.app (op U) ((a.hom ≫ b.hom).val.app (op U.object)
        (modulePullbackPointValue G Ω p t)) =
      ULift.up (gU.pullbackSectionsLE N W ⊤ hW ((schemeDifferentialPair z).2.d x)) := by
  intro Ω hX ΩX Ωf εY ringMapY opensY eΩ he N hN M U gU F κ G a b W hW p x t
  refine (traceKernel_chart_differential_canonical z hP fP X r f ef eΩ he U).elim fun c hc =>
    hc.elim fun s hs => hs.elim fun ha gen => ?_
  refine (gen W hW).elim fun p₀ hp₀ => ?_
  have ht := chartPullbackSectionAgreement_top X f N hN M eΩ U s ha
    ((a.hom ≫ b.hom).val.app (op U.object) (modulePullbackPointValue G Ω p t))
  rw [etaleSectionPullbackPub_eq_pointValue] at ht
  let u := U.toX
  let H := inducedEtaleRingedToposMorphism u hX (SDM U.U)
  let D := inducedEtaleRingedToposMorphism (r.vcomp fP) (SDM Y) hX
  let q := (sectionPairsToEtaleInverseImage hX (SDM U.U) u U.object).hom.app
    (op (OpenAt U.U ⊤)) (chartTopSectionPair X U)
  let c' := c.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u ef.symm
  let C₁ := etaleRingedToposTwoCellIso (SDM Y) hX κ
  let C₂ := etaleRingedToposTwoCellIso (SDM Y) (SDM U.U) c'
  let C₃ := etaleRingedToposCompositionIso (r.vcomp fP) u (SDM Y) hX (SDM U.U)
  let Z := (presheafToSheaf (etaleTopology (schemeStack Y).toSchPseudofunctor)
    (Type 1)).obj (yoneda.obj (OpenAt Y W))
  let pt := (C₁.toGeometricIso.alpha.hom.app Z).hom.app (op U.object) p
  have uniq (v v' : ((D.comp H).geometric.L.obj Z).obj.obj (op (OpenAt U.U ⊤))) : v = v' := by
    have hsub : IsSubterminal (yoneda.obj (OpenAt Y W)) := by
      intro T a b
      ext L y
      exact isSubterminal_chartOpen Y W (a.app L y) (b.app L y)
    let := (D.comp H).geometric.preservesFiniteLimits
    let J₁ := etaleTopology (schemeStack Y).toSchPseudofunctor
    let J₂ := etaleTopology (schemeStack U.U).toSchPseudofunctor
    let T := presheafToSheaf J₁ (Type 1) ⋙ (D.comp H).geometric.L
    apply yonedaEquiv.symm.injective
    apply ((sheafificationAdjunction J₂ (Type 1)).homEquiv _ _).symm.injective
    exact (Stacks.CategoryTheory.IsSubterminal.map_of_preservesFiniteLimits T hsub) _ _
  have hv := modulePullbackPointValue_compIso D H Ω pt q t
  have h₁ := modulePullbackPointValue_twoIso C₁ Ω p t
  have h₂ := modulePullbackPointValue_twoIso C₂ Ω p₀ t
  have h₃ := modulePullbackPointValue_twoIso C₃ Ω
    ((C₂.toGeometricIso.alpha.hom.app Z).hom.app (op (OpenAt U.U ⊤)) p₀) t
  have hn := modulePullbackPointValue_naturality H b.hom q (modulePullbackPointValue D Ω pt t)
  have h₄ := (congrArg (((modulePullbackCompIso D H).hom.app Ω).val.app (op (OpenAt U.U ⊤))).hom
    (h₃.trans (congrArg (fun w => modulePullbackPointValue (D.comp H) Ω w t) (uniq _ _)))).trans hv
  have h₅ := (congrArg (((modulePullbackTwoIso C₃).hom.app Ω).val.app (op (OpenAt U.U ⊤))).hom h₂)
  have h₆ := (congrArg (((modulePullbackCompIso D H).hom.app Ω).val.app (op (OpenAt U.U ⊤))).hom
    h₅).trans h₄
  have h₇ := (congrArg (((modulePullback _ _ H).map b.hom).val.app (op (OpenAt U.U ⊤))).hom h₆).trans hn
  have h₈ := congrArg (fun w => modulePullbackPointValue H M q ((b.hom.val.app (op U.object)).hom w)) h₁
  have hgen := hp₀ x
  have hcast : cast (etaleZariskiDirectImage_obj_eq_top Y Ω W) t = t := eq_of_heq (cast_heq _ _)
  erw [hcast] at hgen
  apply (ModuleCat.mono_iff_injective (s.hom.app (op ⊤))).mp (by infer_instance)
  exact eq_of_heq ((heq_of_eq ht).trans ((cast_heq _ _).trans
    ((heq_of_eq (h₈.trans h₇.symm)).trans hgen.symm)))

end HodgeAtoms.Stack
