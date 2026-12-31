module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPostIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPostCompat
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
  {Pm Pn : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  (Lm : StructureSheafLinearPicardStack J O Pm)
  (Ln : StructureSheafLinearPicardStack J O Pn)
  (H : PicardStackMorphism Pm Pn
    (fun c => Lm.monoidal c.as.unop) (fun c => Ln.monoidal c.as.unop)
    (fun c => Lm.symmetric c.as.unop) (fun c => Ln.symmetric c.as.unop)
    (fun f => Lm.restrictionMonoidal f) (fun f => Ln.restrictionMonoidal f))
  (hH : PicardStackScalarCompatibility Lm Ln H)
  (V : W.toSchPseudofunctor.CoGrothendieck ⥤ Pm.CoGrothendieck)
  (r : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V.obj w).base))
  (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
  (b : ∀ w, (V.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w)))

include hH in
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardLinearPost (c : Pm ⟶ Pn) (γ : c ≅ H.toStrongTrans) (Rm : C ⥤ Pm.CoGrothendieck) (Rn : C ⥤ Pn.CoGrothendieck)
    (hm : IsPicardUnitSection Lm Rm) (hn : IsPicardUnitSection Ln Rn)
    (h : ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Pm) B Lm E u Rm V b r) :
    ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Pn) B Ln E u Rn
      (V ⋙ map c) b r := by
  exact chartForwardPostIso (X := X) (Y := Y) (W := W) B Ln V r u E b c H.toStrongTrans γ Rn hn
    (chartForwardPostCompat (X := X) (Y := Y) (W := W) B Lm Ln H hH V r u E b Rm Rn hm hn h)

end HodgeAtoms.Stack.CotangentLocal
