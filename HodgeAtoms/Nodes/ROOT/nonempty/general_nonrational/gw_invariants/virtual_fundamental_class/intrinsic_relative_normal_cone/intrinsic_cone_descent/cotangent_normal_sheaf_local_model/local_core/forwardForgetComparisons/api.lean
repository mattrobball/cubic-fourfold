module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardForgetUnitMul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardForgetCoherence.api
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
theorem chartForwardForgetComparisons
    (d' : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      let y := V.obj w
      V.obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
        ⟨y.base, ((chartPicardRestrictedLinear q P L).scalar y.base (r w t)).obj y.fiber⟩)
    (d0' : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      let y := V.obj w
      letI := (chartPicardRestrictedLinear q P L).monoidal y.base
      V.obj ((map B.zeroSection).obj ((map ρ).obj w)) ≅
        ⟨y.base, 𝟙_ ((P.over q).obj ⟨op y.base⟩)⟩)
    (hc : normalGlobalScalarCoherence B (chartPicardRestrictedLinear q P L) V r d' d0')
    (hm : normalGlobalScalarUnitMulCoherence B (chartPicardRestrictedLinear q P L) V r d') :
    let Ψ := sliceTotalComparison P q ⋙
      CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q
    ∃ (d : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
        let y := (V ⋙ Ψ).obj w
        (V ⋙ Ψ).obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
          ⟨y.base, (L.scalar y.base (r w t)).obj y.fiber⟩)
      (d0 : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
        let y := (V ⋙ Ψ).obj w
        letI := L.monoidal y.base
        (V ⋙ Ψ).obj ((map B.zeroSection).obj ((map ρ).obj w)) ≅
          ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩),
      (∀ w t, (d w t).hom.base = (d' w t).hom.base.left) ∧
      (∀ w, (d0 w).hom.base = (d0' w).hom.base.left) ∧
      (∀ w, HEq (d0 w).hom (Ψ.map (d0' w).hom)) ∧
      normalGlobalScalarCoherence B L (V ⋙ Ψ) r d d0 ∧
      normalGlobalScalarUnitMulCoherence B L (V ⋙ Ψ) r d := by
  intro Ψ
  refine ⟨fun w t => Ψ.mapIso (d' w t), fun w => Ψ.mapIso (d0' w),
    fun _ _ => rfl, fun _ => rfl, fun _ => HEq.rfl,
    ?_, ?_⟩
  · exact chartForwardForgetCoherence B L q V r d' d0' hc _ _
      (fun _ _ => HEq.rfl) (fun _ => HEq.rfl)
  · exact chartForwardForgetUnitMul B L q V r d' hm _ (fun _ _ => HEq.rfl)

end HodgeAtoms.Stack.CotangentLocal
