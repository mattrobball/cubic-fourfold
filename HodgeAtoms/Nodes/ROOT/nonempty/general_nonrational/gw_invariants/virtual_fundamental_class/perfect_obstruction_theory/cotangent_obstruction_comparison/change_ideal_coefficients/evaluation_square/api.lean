module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.chart_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.ihom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_cohom.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_cohom.api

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
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512

universe u

/-- If the two realizations preserve evaluation with the same differential
identification, compatibility on ideal sections implies the chart square. -/
theorem dmChartCoefficientSquare_of_evaluations
    {X : AlgSpace.{u}} {Z : Scheme.{u}} (π : X ⟶ AlgSpace.ofScheme.obj Z)
    {N N' : Z.Modules} (v : N ⟶ N') (h : N.IsQuasicoherent) (h' : N'.IsQuasicoherent)
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P Y) (πP : StackInGroupoids.Hom P T)
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (Ω : DifferentialStackModules Y) {J J' : DifferentialStackModules T} (α : J ⟶ J') :
    let hX := algebraicSpace_isDeligneMumford X
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y))
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let ΩX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      (restrictModuleToSchemeCharts X).obj
        (dmModulePullbackObj hP hX r (dmModulePullbackObj hY hP fP Ω))
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
    let RT := structureSheafCommRing T.toSchPseudofunctor
    let va := (modulePullback RT RP (inducedEtaleRingedToposMorphism πP hT hP)).map α
    let L := modulePullback RP RX (inducedEtaleRingedToposMorphism r hP hX)
    let G : DifferentialStackModules (ofAlgSpace X) ⥤ SheafOfModules.{u+1} (ringCatSheaf RC) :=
      restrictModuleToSchemeCharts X
    let K := quasiCoherentPullback X Z π N h
    let K' := quasiCoherentPullback X Z π N' h'
    let D := SheafOfModules.toSheaf (ringCatSheaf RC)
    let W (I : DifferentialStackModules T) :=
      dmTensorCoefficientOnSchemeCharts hY hT hP fP πP X r TY I
    let B₀ (I : DifferentialStackModules T) :=
      G.obj (dmModulePullbackObj hP hX r (dmModulePullbackObj hT hP πP I))
    let Charts := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
    ∀ {B : SheafOfModules.{u+1} (ringCatSheaf RC)}
      (e : ΩX ≅ B) (j : B₀ J ≅ K) (j' : B₀ J' ≅ K')
      (c : W J ≅ (ihom B).obj K) (c' : W J' ≅ (ihom B).obj K')
      (φ : D.obj ((ihom B).obj K) ⟶ D.obj ((ihom B).obj K')),
      (e.hom ⊗ₘ c.hom) ≫ (ihom.ev B).app K =
        dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J ≫ j.hom →
      (e.hom ⊗ₘ c'.hom) ≫ (ihom.ev B).app K' =
        dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J' ≫ j'.hom →
      (∀ (U : Charts) (s : (B₀ J).val.obj (op U)),
        (j'.hom.val.app (op U) ((G.map (L.map va)).val.app (op U) s)).down =
          ((Scheme.Modules.pullback (schemeChartToBase U (algebraicSpaceStackMap π))).map v).app
            ⊤ (j.hom.val.app (op U) s).down) →
      (∀ (U : Charts) (t : ((ihom B).obj K).val.obj (op U)) (x : B.val.obj (op U)),
        let ev := (SheafOfModules.ihomObjEquiv (R := RC) B K U t).val.app (op (Over.mk (𝟙 U)))
        let ev' := (SheafOfModules.ihomObjEquiv (R := RC) B K' U
          (φ.hom.app (op U) t)).val.app (op (Over.mk (𝟙 U)))
        ev' x = ULift.up (((Scheme.Modules.pullback
          (schemeChartToBase U (algebraicSpaceStackMap π))).map v).app ⊤ (ev x).down)) →
      dmChartCoefficientSquare hY hT hP fP πP X r TY α (D.mapIso c) (D.mapIso c') φ := by
  intro hX TY RC ΩX RP RX RT va L G K K' D W B₀ Charts B e j j' c c' φ hc hc' hw hφ
  have hn := dmTensorCoefficientEvaluation_map hY hT hP fP πP X r Ω α
  dsimp only at hn
  let a : B₀ J ⟶ B₀ J' := G.map (L.map va)
  let u : W J ⟶ W J' := G.map (L.map (𝟙 (dmModulePullbackObj hY hP fP TY) ⊗ₘ va))
  let ev : ΩX ⊗ W J ⟶ B₀ J := dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J
  let ev' : ΩX ⊗ W J' ⟶ B₀ J' := dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J'
  have hf := chartCoefficientMap_of_section_formula X π v h h'
    (A := ΩX) (B := B) (J := B₀ J) (J' := B₀ J') (L := W J) (L' := W J')
    e j j' a ev ev' u c.hom c'.hom hc hc'
  have hu : (𝟙 ΩX ⊗ₘ u) ≫ ev' = ev ≫ a := by
    dsimp only [u, ev, ev', a, L, va, G, RT, RX, RP, W, B₀, ΩX, hX, TY, RC]
    exact hn
  obtain ⟨ψ, hs, hv⟩ := hf hu hw
  have hp : D.map ψ = φ := by
    apply ihomMap_ext_of_evaluation B K'
    intro U t x
    exact (hv U t x).trans (hφ U t x).symm
  have hh := congrArg D.map hs
  rw [Functor.map_comp, Functor.map_comp, hp] at hh
  exact hh

end HodgeAtoms.Stack
