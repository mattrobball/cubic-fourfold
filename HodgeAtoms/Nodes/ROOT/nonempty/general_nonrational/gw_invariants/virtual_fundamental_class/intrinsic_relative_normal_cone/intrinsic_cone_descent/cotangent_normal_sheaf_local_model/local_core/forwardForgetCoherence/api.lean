module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_data.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted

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
theorem chartForwardForgetCoherence
    (d' : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      let y := V.obj w
      V.obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
        ⟨y.base, ((chartPicardRestrictedLinear q P L).scalar y.base (r w t)).obj y.fiber⟩)
    (d0' : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      let y := V.obj w
      letI := (chartPicardRestrictedLinear q P L).monoidal y.base
      V.obj ((map B.zeroSection).obj ((map ρ).obj w)) ≅
        ⟨y.base, 𝟙_ ((P.over q).obj ⟨op y.base⟩)⟩)
    (hc : normalGlobalScalarCoherence B (chartPicardRestrictedLinear q P L) V r d' d0') :
    let Ψ := sliceTotalComparison P q ⋙
      CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q
    ∀ (d : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
        let y := (V ⋙ Ψ).obj w
        (V ⋙ Ψ).obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
          ⟨y.base, (L.scalar y.base (r w t)).obj y.fiber⟩)
      (d0 : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
        let y := (V ⋙ Ψ).obj w
        letI := L.monoidal y.base
        (V ⋙ Ψ).obj ((map B.zeroSection).obj ((map ρ).obj w)) ≅
          ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩),
      (∀ w t, HEq (d w t).hom (Ψ.map (d' w t).hom)) →
      (∀ w, HEq (d0 w).hom (Ψ.map (d0' w).hom)) →
      normalGlobalScalarCoherence B L (V ⋙ Ψ) r d d0 := by
  intro Ψ d d0 hd hd0
  have hdEq : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      (d w t).hom = Ψ.map (d' w t).hom :=
    fun w t => eq_of_heq (hd w t)
  have hd0Eq : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      (d0 w).hom = Ψ.map (d0' w).hom :=
    fun w => eq_of_heq (hd0 w)
  have hΨmap : ∀ {x y : (P.over q).CoGrothendieck} (f : x ⟶ y),
      Ψ.map f = (coGrothendieckPrecomp (Over.forget q) P).map f :=
    fun f => sliceTotalComparison_map_left P q f
  rw [normalGlobalScalarCoherence_iff]
  have hcoh'' := (normalGlobalScalarCoherence_iff B (chartPicardRestrictedLinear q P L)
    V r d' d0').mp hc
  refine ⟨?_, ?_⟩
  · intro w
    obtain ⟨h0', hz'⟩ := hcoh''.1 w
    refine ⟨h0', ?_⟩
    have hz := congrArg Ψ.map hz'
    simp only [Functor.map_comp, eqToHom_map] at hz
    have hzero : Ψ.map ((Pseudofunctor.CoGrothendieck.ι (P.over q) (V.obj w).base).map
          (((chartPicardRestrictedLinear q P L).scalarZero (V.obj w).base).hom.app
            (V.obj w).fiber)) =
        (Pseudofunctor.CoGrothendieck.ι P (V.obj w).base.left).map
          ((L.scalarZero (V.obj w).base.left).hom.app (V.obj w).fiber) := by
      rw [hΨmap]
      exact eq_of_heq (chartReindexZero (Over.forget q) (O.over q) O (𝟙 _) P L
        (chartPicardRestrictedLinear q P L) (chartScalarReindexSlice q O P L)
        (V.obj w).base (V.obj w).fiber)
    rw [hzero] at hz
    rw [← hdEq w 0, ← hd0Eq w] at hz
    exact hz
  · intro z w f s s' eV
    obtain ⟨hRes', hrestr'⟩ := hcoh''.2 f s
    have hRes : r z s' = O.obj.map ((V ⋙ Ψ).map f).base.op (r w s) := hRes'
    refine ⟨hRes, ?_⟩
    obtain ⟨hsc, hscHeq⟩ := chartReindexScaled (Over.forget q) (O.over q) O (𝟙 _) P L
      (chartPicardRestrictedLinear q P L) (chartScalarReindexSlice q O P L)
      (V.map f) (r w s) (r z s') hRes'
    have hscHeq' : HEq (Ψ.map (normalPicardScaledArrowFrom (chartPicardRestrictedLinear q P L)
          (V.map f) (r w s) (r z s') hRes'))
        (normalPicardScaledArrowFrom L ((V ⋙ Ψ).map f) (r w s) (r z s') hRes) := hscHeq
    have htransport : Ψ.map (normalPicardScaledArrowFrom (chartPicardRestrictedLinear q P L)
          (V.map f) (r w s) (r z s') hRes') =
        normalPicardScaledArrowFrom L ((V ⋙ Ψ).map f) (r w s) (r z s') hRes :=
      eq_of_heq hscHeq'
    have hh := congrArg Ψ.map hrestr'
    simp only [Functor.map_comp] at hh
    rw [htransport] at hh
    rw [← hdEq w s, ← hdEq z s'] at hh
    exact hh

end HodgeAtoms.Stack.CotangentLocal
