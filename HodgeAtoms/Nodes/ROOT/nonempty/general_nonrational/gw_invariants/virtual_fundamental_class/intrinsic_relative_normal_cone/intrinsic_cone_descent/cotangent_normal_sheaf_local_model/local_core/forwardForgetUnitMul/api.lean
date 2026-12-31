module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_data.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api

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
theorem chartForwardForgetUnitMul
    (d' : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      let y := V.obj w
      V.obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
        ⟨y.base, ((chartPicardRestrictedLinear q P L).scalar y.base (r w t)).obj y.fiber⟩)
    (hm : normalGlobalScalarUnitMulCoherence B (chartPicardRestrictedLinear q P L) V r d') :
    let Ψ := sliceTotalComparison P q ⋙
      CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q
    ∀ (d : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
        let y := (V ⋙ Ψ).obj w
        (V ⋙ Ψ).obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
          ⟨y.base, (L.scalar y.base (r w t)).obj y.fiber⟩),
      (∀ w t, HEq (d w t).hom (Ψ.map (d' w t).hom)) →
      normalGlobalScalarUnitMulCoherence B L (V ⋙ Ψ) r d := by
  intro Ψ d hdHEq
  have hdEq : d = fun w t => Ψ.mapIso (d' w t) := by
    funext w t
    apply Iso.ext
    exact eq_of_heq (hdHEq w t)
  subst hdEq
  have hΨmap : ∀ {x y : (P.over q).CoGrothendieck} (f : x ⟶ y),
      Ψ.map f = (coGrothendieckPrecomp (Over.forget q) P).map f :=
    fun f => sliceTotalComparison_map_left P q f
  have map_eqToHomΨ : ∀ {x y : (P.over q).CoGrothendieck} (h : x = y),
      Ψ.map (eqToHom h) = eqToHom (congrArg Ψ.obj h) := by
    intro x y h
    cases h
    simp
  rw [normalGlobalScalarUnitMulCoherence_iff]
  have hunitmul'' := (normalGlobalScalarUnitMulCoherence_iff B
    (chartPicardRestrictedLinear q P L) V r d').mp hm
  refine ⟨?_, ?_⟩
  · intro w
    obtain ⟨h1', hone'⟩ := hunitmul''.1 w
    refine ⟨h1', ?_⟩
    have hh := congrArg Ψ.map hone'
    simp only [Functor.map_comp, map_eqToHomΨ] at hh
    rw [CategoryTheory.Functor.map_id Ψ (V.obj w)] at hh
    have hK1 : Ψ.map ((Pseudofunctor.CoGrothendieck.ι (P.over q) (V.obj w).base).map
          (((chartPicardRestrictedLinear q P L).scalarOne (V.obj w).base).hom.app
            (V.obj w).fiber))
        = (Pseudofunctor.CoGrothendieck.ι P (V.obj w).base.left).map
          ((L.scalarOne (V.obj w).base.left).hom.app (V.obj w).fiber) := by
      rw [hΨmap]
      have hsc : (chartPicardRestrictedLinear q P L).scalarOne (V.obj w).base =
          L.scalarOne (V.obj w).base.left := rfl
      exact eq_of_heq (chartReindexVertical (Over.forget q) P (V.obj w).base
        (congrArg (fun F => F.obj (V.obj w).fiber)
          (chartPicardRestrictedLinear_scalar q P L (V.obj w).base 1)) rfl
        (heq_of_eq (by rw [hsc])))
    rw [hK1] at hh
    exact hh
  · intro z s t y zt IN IP scaled
    obtain ⟨hm', hRes', hmul'⟩ := hunitmul''.2 z s t
    have hRes : r zt s = O.obj.map (Ψ.mapIso (d' z t)).hom.base.op (r z s) := hRes'
    refine ⟨hm', hRes, ?_⟩
    have hh := congrArg Ψ.map hmul'
    simp only [Functor.map_comp, map_eqToHomΨ] at hh
    have hKmul : Ψ.map ((Pseudofunctor.CoGrothendieck.ι (P.over q) (V.obj z).base).map
          (((chartPicardRestrictedLinear q P L).scalarMul (V.obj z).base
            (r z s) (r z t)).hom.app (V.obj z).fiber))
        = (Pseudofunctor.CoGrothendieck.ι P (V.obj z).base.left).map
          ((L.scalarMul (V.obj z).base.left (r z s) (r z t)).hom.app (V.obj z).fiber) := by
      rw [hΨmap]
      exact eq_of_heq (chartReindexMul (Over.forget q) (O.over q) O (𝟙 _) P L
        (chartPicardRestrictedLinear q P L) (chartScalarReindexSlice q O P L)
        (V.obj z).base (r z s) (r z t) (V.obj z).fiber)
    have hKscaled : Ψ.map (normalPicardScaledArrowFrom
          (chartPicardRestrictedLinear q P L) (d' z t).hom (r z s) (r zt s) hRes')
        = normalPicardScaledArrowFrom L (Ψ.mapIso (d' z t)).hom (r z s) (r zt s) hRes := by
      obtain ⟨hsc, hscHeq⟩ := chartReindexScaled (Over.forget q) (O.over q) O (𝟙 _) P L
        (chartPicardRestrictedLinear q P L) (chartScalarReindexSlice q O P L)
        (d' z t).hom (r z s) (r zt s) hRes'
      rw [hΨmap]
      exact eq_of_heq hscHeq
    rw [hKmul, hKscaled] at hh
    exact hh

end HodgeAtoms.Stack.CotangentLocal
