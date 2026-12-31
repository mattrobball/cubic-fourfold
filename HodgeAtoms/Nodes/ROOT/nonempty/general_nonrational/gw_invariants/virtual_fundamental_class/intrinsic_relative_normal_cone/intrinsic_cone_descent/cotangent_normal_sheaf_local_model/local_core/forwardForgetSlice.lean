module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardForgetComparisons.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardForgetZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

variable {Base : Scheme.{0}} {X Y W : StackInGroupoids.{0}}
  {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {pY : Y.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
  (B : HodgeAtoms.Cones.PointedContractingA1Action Y W ρ pY)
  {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{1}}
  {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  (L : StructureSheafLinearPicardStack J O P) (q : C)
  (V : W.toSchPseudofunctor.CoGrothendieck ⥤ (P.over q).CoGrothendieck)
  (r : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V.obj w).base.left))
  (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
  (b : ∀ w, (V.obj w).base.left ≅ E.obj ((map u).obj ((map ρ).obj w)))

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardForgetSlice
    (τ : map u ⋙ E ⟶ (Functor.const _).obj q)
    (β : ∀ w, (V.obj w).base ≅ (Over.lift (map u ⋙ E) τ).obj ((map ρ).obj w))
    (hb : ∀ w, (β w).hom.left = (b w).hom)
    (R : C ⥤ P.CoGrothendieck) (R' : Over q ⥤ (P.over q).CoGrothendieck)
    (hR : IsPicardUnitSection L R) (hR' : IsPicardUnitSection (chartPicardRestrictedLinear q P L) R')
    (h : ChartForwardScalarSource (X := Y) (Y := Y) (W := W) (P := P.over q)
      B (chartPicardRestrictedLinear q P L) (Over.lift (map u ⋙ E) τ)
      (𝟙 Y.toSchPseudofunctor) R' V β r) :
    ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := P) B L E u R
      ((V ⋙ sliceTotalComparison P q) ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q)
      b r := by
  obtain ⟨d', d0', δ', hb1', hb2', heq', hcoh', hunitmul'⟩ := h.comparisons
  obtain ⟨d, d0, hdBase, hd0Base, hd0Hom, hcoh, hmul⟩ :=
    chartForwardForgetComparisons B L q V r d' d0' hcoh' hunitmul'
  obtain ⟨δ, hδ⟩ := chartForwardForgetZero B L q V u E b τ β hb R R' hR hR' d0' δ' heq'
  let i : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
  have hb1 : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)), (d w t).hom.base ≫ (b w).hom =
      (b ⟨w.base, (B.m w.base t).obj w.fiber⟩).hom ≫
        E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor w.base).map
          (((u.app ⟨op w.base⟩).toFunctor).map
            (HodgeAtoms.Cones.scalarOverAt ρ pY B.action B.action_over w.base t w.fiber))) := by
    intro w t
    have h := congrArg (Over.forget q).map (hb1' w t)
    rw [Functor.map_comp, Functor.map_comp] at h
    simp only [Over.forget_map] at h
    have key : (map u).map ((Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor w.base).map
        ((i.app ⟨op w.base⟩).toFunctor.map
          (HodgeAtoms.Cones.scalarOverAt ρ pY B.action B.action_over w.base t w.fiber))) =
        (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor w.base).map
          (((u.app ⟨op w.base⟩).toFunctor).map
            (HodgeAtoms.Cones.scalarOverAt ρ pY B.action B.action_over w.base t w.fiber)) :=
      coGrothendieck_map_ι_map u w.base _
    have e4 : ((Over.lift (map u ⋙ E) τ).map
        ((Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor w.base).map
          ((i.app ⟨op w.base⟩).toFunctor.map
            (HodgeAtoms.Cones.scalarOverAt ρ pY B.action B.action_over w.base t w.fiber)))).left =
        E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor w.base).map
          (((u.app ⟨op w.base⟩).toFunctor).map
            (HodgeAtoms.Cones.scalarOverAt ρ pY B.action B.action_over w.base t w.fiber))) :=
      congrArg E.map key
    rw [hb w, hb ⟨w.base, (B.m w.base t).obj w.fiber⟩, e4] at h
    rw [hdBase w t]
    exact h
  have hb2 : ∀ w : W.toSchPseudofunctor.CoGrothendieck, (d0 w).hom.base ≫ (b w).hom =
      (b ((map B.zeroSection).obj ((map ρ).obj w))).hom ≫
        E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor w.base).map
          (((u.app ⟨op w.base⟩).toFunctor).map
            ((((B.zeroSection_over).hom.as.app ⟨op w.base⟩).toNatTrans.app
              ((map ρ).obj w).fiber)))) := by
    intro w
    have h := congrArg (Over.forget q).map (hb2' w)
    rw [Functor.map_comp, Functor.map_comp] at h
    simp only [Over.forget_map] at h
    have key : (map u).map ((Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor w.base).map
        ((i.app ⟨op w.base⟩).toFunctor.map
          ((((B.zeroSection_over).hom.as.app ⟨op w.base⟩).toNatTrans.app
            ((map ρ).obj w).fiber)))) =
        (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor w.base).map
          (((u.app ⟨op w.base⟩).toFunctor).map
            ((((B.zeroSection_over).hom.as.app ⟨op w.base⟩).toNatTrans.app
              ((map ρ).obj w).fiber))) :=
      coGrothendieck_map_ι_map u w.base _
    have e4 : ((Over.lift (map u ⋙ E) τ).map
        ((Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor w.base).map
          ((i.app ⟨op w.base⟩).toFunctor.map
            ((((B.zeroSection_over).hom.as.app ⟨op w.base⟩).toNatTrans.app
              ((map ρ).obj w).fiber))))).left =
        E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor w.base).map
          (((u.app ⟨op w.base⟩).toFunctor).map
            ((((B.zeroSection_over).hom.as.app ⟨op w.base⟩).toNatTrans.app
              ((map ρ).obj w).fiber)))) :=
      congrArg E.map key
    rw [hd0Base w]
    rw [hb w, hb ((map B.zeroSection).obj ((map ρ).obj w)), e4] at h
    exact h
  exact ⟨d, d0, δ, hb1, hb2, fun w => (hd0Hom w).trans (hδ w), hcoh, hmul⟩

end HodgeAtoms.Stack.CotangentLocal
